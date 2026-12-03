(* DGzA_6X: the AU deflate() walk lemmas gzr3b_blkS. *)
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
  ZIface GzHeader DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate DeflateGz LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflStgA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflChainA_M. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflPreA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKitDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CkNullF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_R0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require L1SymSplitE1.   
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   
Local Ltac symex_read_hook ::= sh_rd.

Lemma sh_top_leS : forall x, x <= 2 ^ 64 -> x / 2 ^ 3 + 2147450881 <= 2 ^ 64.
Proof. intros x Hx. assert (x / 2 ^ 3 <= 2 ^ 61) by (apply Z.div_le_upper_bound; lia). lia. Qed.
Lemma sh_bot_leS : forall x, 0 <= x -> 0 <= x / 2 ^ 3 + 2147450880.
Proof. intros x Hx. assert (0 <= x / 2 ^ 3) by (apply Z.div_pos; lia). lia. Qed.
#[local] Ltac symex_auto ::=
  try solve [ lazymatch goal with
              | |- ?x / 2 ^ 3 + 2147450881 <= 2 ^ 64 => apply (sh_top_leS x); lia
              | |- 0 <= ?x / 2 ^ 3 + 2147450880 => apply (sh_bot_leS x); lia
              end
            | assumption
            | reflexivity
            | (lazymatch goal with |- ?G => symex_arith_prop G end); lia
            | symex_ret_auto
            | symex_read_auto
            | symex_store_auto
            | symex_sok_auto
            | lia
            | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
Variable AHEAPa : ABase.alayout -> footprint -> AsanCtrl.astate -> list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : AsanCtrl.astate) (LB : list ABase.ablock).
Local Abbreviation strm := (p_strm p).
Local Abbreviation SP := (sp - 256).
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K DEFL_FR6a.
Hypothesis HF : DKF RNG K S sp p zp ds.
(* the heap at any memory that agrees with deflate()'s entry memory outside its regions and keeps its cells (from
   the heap at entry by FrameHeapA.aheap_frame_a: every ZRF range is a client range) *)
Hypothesis HKM : forall m', agree_out (ZRF K S sp p zp ds) mem m' -> (forall x, mem x <> None -> m' x <> None) ->
  AHEAPa L RNG st LB m'.

Hypothesis CRCNF : crc32_null_run6aF.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis HROMI : forall m, ROM m -> Mem.mem_inv s6a_segs m.
(* the window under deflate()'s frame holds flush_pending's 96 bytes and __asan_memcpy's 4096 (and crc32's 144) *)
Hypothesis HKW : DEFL_FR6a + 112 + 4096 <= K.
Let HH : DKH ROM mem S p zp ds flush ra sp K DEFL_FR6a := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K DEFL_FR6a).
Local Abbreviation AF := (AF6a S p zp ds sp K DEFL_FR6a).
Local Abbreviation STMT := (dstg_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB).
Local Abbreviation DREG := (dregA S p flush sp).

Let FRf : rng RNG (sp - K) K := ltac:(eapply FRfD; eassumption).

Let FRi : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) := ltac:(eapply FRiD; eassumption).
Let FRs : rng RNG S 5968 := ltac:(eapply FRsD; eassumption).
Let FRp : rng RNG (p_pending_buf p) (ds_lit_bufsize ds * 4) := ltac:(eapply FRpD; eassumption).
Let FRz : rng RNG strm 112 := ltac:(eapply FRzD; eassumption).
Let FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1) :=
  ltac:(eapply FRsdD; eassumption).
Let FRpd : rng RNG (p_pending_buf p / 2 ^ 3 + 2147450880)
             ((p_pending_buf p + ds_lit_bufsize ds * 4 - 1) / 2 ^ 3 - p_pending_buf p / 2 ^ 3 + 1) :=
  ltac:(eapply FRpdD; eassumption).
Let FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1) :=
  ltac:(eapply FRzdD; eassumption).
Let FRis : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) := ltac:(eapply FRisD; eassumption).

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
             lazymatch T with @id _ _ => fail | _ => idtac end;
             tryif is_arithZ T then change (id T) in H else clear H
         end;
  repeat match goal with H : @id _ ?T |- _ => change T in H end.
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].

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

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

(* a disjointness between two of deflate()'s regions (the frame, the state, the pending buffer, the stream): the
   regions' pairwise apartness, brought in only here (each is a disjunction, and lia splits on all of them) *)
Local Ltac apart_close :=
  lazymatch goal with |- _ \/ _ => idtac end;
  let A01 := fresh "A" in let A05 := fresh "A" in let A06 := fresh "A" in
  let A15 := fresh "A" in let A16 := fresh "A" in let A56 := fresh "A" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56; lia.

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
            | first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]
            | symexF_acc
            | spill_rd
            | apart_close ].

Local Ltac side_fast :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= 2 ^ 64 => first [ apply (sh_top_leS x); lia | side_closer ]
  | |- 0 <= ?x / 2 ^ 3 + 2147450880 => first [ apply (sh_bot_leS x); lia | side_closer ]
  | |- _ => side_closer
  end.
Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCA in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_fast
  end.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

(* a register at the run's end: kept from the entry, or the run's value *)
Local Ltac reg1 HR Hfr :=
  first [ lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

(* the registers at an entry, one In fact each *)
Local Ltac dreg_at HREG r v H := pose proof (HREG r v ltac:(cbn [dreg_of app In]; tauto)) as H.

(* the frame cells across the run's frame stores *)
Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqD; [reflexivity | first [reflexivity | lia] | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | first [reflexivity | lia] | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 256, HB1 : sp - 256 + 256 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end ]);
  try assumption.

(* a model fact about the pending count across the header's setters *)

Local Ltac lia_nd0 := repeat match goal with H : _ \/ _ |- _ => clear H end; lia.
Local Ltac lia_nd := first [ lia_nd0 | lia ].

Local Ltac clear_band := repeat match goal with H : _ \/ _ |- _ =>
  match type of H with context [17594333495296] => clear H end end.
Local Ltac gzsc :=
  first [ reflexivity | (rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status; lia_nd0) | (rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status; clear_band; lia) | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status;
          lia
        | vm_compute; reflexivity ].

(* a store's range inside ZRF (the state, the pending buffer, the stream) *)
Local Ltac in_zrf :=
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; unfold ZRF, ds6_SIZE, zsl_SIZE; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; first [ (clear - Hx; lia) | lia_nd0 | (clear_band; lia) | lia ].

(* the side goals of a kit lemma, by shape: the Section's hypotheses, the walk's own fact, the arithmetic *)
Local Ltac kit_side :=
  lazymatch goal with
  | |- DKHA _ _ _ _ _ _ _ _ _ _ _ => exact HA
  | |- DKF _ _ _ _ _ _ _ => exact HF
  | |- DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ => idtac
  | |- AF6a _ _ _ _ _ _ _ _ => idtac
  | |- FRMSD _ _ _ /\ _ => idtac
  | |- forall x, _ <= x < _ -> in_franges _ x => in_zrf
  | |- _ <= _ \/ _ <= _ => rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; first [ lia_nd0 | (clear_band; lia) | lia ]
  | |- _ => first [ (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia_nd0) | gzsc | (rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia) ]
  end.

(* DI, AF and the frame cells across a chain of stores outside the frame *)
Local Ltac af_chain := repeat (eapply AF_wbytes_ZD; kit_side).
Local Ltac fr_chain := repeat (eapply frame_keep3D; kit_side).

(* the frame, the state, the pending buffer and the stream pairwise apart *)
Local Ltac aparts :=
  let A01 := fresh "A01" in let A05 := fresh "A05" in let A06 := fresh "A06" in
  let A15 := fresh "A15" in let A16 := fresh "A16" in let A56 := fresh "A56" in
  apartF 0%nat 1%nat A01; apartF 0%nat 5%nat A05; apartF 0%nat 6%nat A06;
  apartF 1%nat 5%nat A15; apartF 1%nat 6%nat A16; apartF 5%nat 6%nat A56.

(** * The record (deflate()'s call premises over its entry memory) *)
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
Variables (G E N C : Z) (gzh : gz_header).
Hypothesis HGX : gzx_cellsA mem G E N C gzh.
Hypothesis HGA : gzx_apartA S p zp ds sp K L G E N C gzh.
Hypothesis HGS : DeflPremA.gzx_shA mem RNG G E N C gzh.

Let FRg : rng RNG G 80 := ltac:(pose proof HGS as ((_ & _ & H & _) & _); exact H).
Let FRgd : rng RNG (G / 2 ^ 3 + 2147450880) ((G + 80 - 1) / 2 ^ 3 - G / 2 ^ 3 + 1) :=
  ltac:(pose proof HGS as ((_ & _ & _ & H) & _); pose proof HGX as (G0 & _);
        exact (wsr_divK RNG G 80 ltac:(lia) ltac:(lia) H)).

Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | context [G] => eapply (rng_acc_litZ _ _ _ _ _ _ FRgd); [reflexivity | lia | div_lia0]
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRis); [reflexivity | lia | shadow_num; div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [G] => acc_by FRg
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | acc_by FRis]
      end
  end.

(* the last-resort apartness closer, with the record's hull apart from the regions (from a 12 <= PBL in context) *)
Local Ltac apart_closeB :=
  lazymatch goal with |- _ \/ _ => idtac end;
  (* one apartness fact at a time: lia splits each disjunction it is given *)
  first [ pose proof (DGS_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA); lia
        | match goal with H : 12 <= ds_lit_bufsize ds * 4 |- _ =>
            pose proof (DGP_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA ltac:(lia)); lia end
        | pose proof (DGZ_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA); lia
        | pose proof (DGF_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA
                        ltac:(pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA); unfold DEFL_FR6a in *; lia)); lia
        | let A := fresh "A" in apartF 1%nat 5%nat A; lia
        | let A := fresh "A" in apartF 0%nat 1%nat A; lia
        | let A := fresh "A" in apartF 0%nat 5%nat A; lia
        | let A := fresh "A" in apartF 0%nat 6%nat A; lia
        | let A := fresh "A" in apartF 1%nat 6%nat A; lia
        | let A := fresh "A" in apartF 5%nat 6%nat A; lia
        | aparts; lia ].

Local Ltac side_closerB :=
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
            | first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ]
            | symexF_acc
            | spill_rd
            | div_lia0
            | apart_closeB ].

(* the stops of this text's record walks: the third block's two ends, D_EXB, the epilogue. The other record
   blocks' ends and their callee are listed by the texts that walk to them (as ruled for DGzA_9 and DGzA_4) *)
Definition dgCBX : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0xff0)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1224));
       (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1488)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2c08))] [].

Local Ltac run_genB pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCBX in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closerB
  end.

Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac obF_acc :=
  unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac scm :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closerB
  end.
Local Ltac apb_1 :=
  lazymatch goal with |- _ \/ _ => idtac end;
  pose proof (DGS_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA); lia.
Local Ltac apb_2 :=
  lazymatch goal with |- _ \/ _ => idtac end;
  match goal with H : 12 <= ds_lit_bufsize ds * 4 |- _ =>
            pose proof (DGP_lG _ _ _ _ _ _ _ _ _ _ _ _ HGA ltac:(lia)); lia end.
Local Ltac apb_5 :=
  lazymatch goal with |- _ \/ _ => idtac end;
  let A := fresh "A" in apartF 1%nat 5%nat A; lia.
Local Ltac apb_6 :=
  lazymatch goal with |- _ \/ _ => idtac end;
  let A := fresh "A" in apartF 0%nat 1%nat A; lia.
Local Ltac apb_7 :=
  lazymatch goal with |- _ \/ _ => idtac end;
  let A := fresh "A" in apartF 0%nat 5%nat A; lia.
Local Ltac scb_2 :=
  first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ].
Local Ltac scb_3 :=
  change (2 ^ 3) with 8 in *; zcond_close.
Local Ltac scb_8 :=
  rewrite Z.mod_small by lia; sh_rd.
Local Ltac scb_12 :=
  first [ (keep_arith; change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia)
                    | (change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia) ].
Local Ltac scb_14 :=
  spill_rd.
Local Ltac run_genB_open pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCBX in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF_open s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.

(* the record's cells and its 80-byte shadow at a stage memory m, opened *)
Local Ltac open_rec HDI m1 m Y :=
  let DA := fresh "DA" in
  assert (DA : forall o (w : nat), In (o, Z.of_nat w) gzx_rcellsA ->
                 disj_franges (ZRF K S sp p zp ds) (G + o) (Z.of_nat w))
    by (intros o w Hin; eapply disj_zrf_of_gzxD; pose proof HGA as (AG & _); exact (AG o (Z.of_nat w) Hin));
  let SG := fresh "SG" in let WG := fresh "WG" in
  pose proof HGS as ((SG & WG & _ & _) & _);
  let WG1 := fresh "WG1" in
  assert (WG1 : G + 80 <= 2 ^ 47) by (destruct WG as (WG' & _); unfold amem_rng, SHB, HIGHMEM_LO in WG'; lia);
  apply (shz_mD ROM mem S p zp ds flush ra sp K HA m1 m Y) in SG; [| exact HDI | lia | lia | exact WG1];
  apply shz_shz0D in SG; [| rewrite Zplus_mod; match goal with H : G mod 8 = 0 |- _ => rewrite H end; reflexivity
                         | lia | lia];
  clear WG.

Definition R3REGSX (regs : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 16)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 16) / 2 ^ 3 + 2147450880) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 56) / 2 ^ 3 + 2147450880).

Local Ltac open_r3 HR3 := let P2 := fresh "P2" in let P21 := fresh "P21" in let P19 := fresh "P19" in
  let P8 := fresh "P8" in let P10 := fresh "P10" in let P15 := fresh "P15" in let P16 := fresh "P16" in
  destruct HR3 as (P2 & P21 & P19 & P8 & P10 & P15 & P16).

Local Ltac r3_pins :=
  constr:([(2, EVar 33%nat); (21, ELit 2147450880); (19, EVar 32%nat); (8, EAdd (EVar 32%nat) (ELit 40));
           (10, EAdd (EVar 32%nat) (ELit 16));
           (15, EAdd (EShr (EAdd (EVar 32%nat) (ELit 16)) 3) (ELit 2147450880));
           (16, EAdd (EShr (EAdd (EVar 32%nat) (ELit 56)) 3) (ELit 2147450880))]).

Local Ltac open_fr3 HFR3 :=
  let HSPL3 := fresh "HSPL3" in let H176 := fresh "H176" in let Q136 := fresh "Q136" in
  pose proof HFR3 as (_ & HSPL3 & H176); unfold SPLD in HSPL3; unfold SPLD176 in H176;
  pose proof HSPL3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Q136 & _); unfold cell, DEFL_FR6a in Q136, H176.

Local Ltac lxor_close :=
  try (lazymatch goal with |- Z.lxor (if ?b1 then 1 else 0) (if ?b2 then 1 else 0) <> 0 =>
         let E1 := fresh "E" in let E2 := fresh "E" in
         destruct b1 eqn:E1; destruct b2 eqn:E2; cbn;
         first [ lia
               | exfalso; first [apply Z.ltb_lt in E1 | apply Z.ltb_ge in E1];
                 first [apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2]; lia ] end).

Definition gzr3b_stX (h : gz_header) (Y : deflate_state) : deflate_state :=
  let s := put_byte Y (Z.land (gzh_os h) 255) in
  match gzh_extra h with
  | Some _ => put_byte (put_byte s (Z.land (gzh_extra_len h) 255)) (Z.land (Z.shiftr (gzh_extra_len h) 8) 255)
  | None => s
  end.

(* a low byte the code stores from a 32-bit field it loaded (lw: sign-extended; lwu, then srl) *)
Local Ltac low_byte :=
  first [ rewrite land255_modA; rewrite ?szwrap_low8A;
          match goal with Ex : ?x = ?v mod 2 ^ 32 |- context [?x mod 2 ^ 8] => rewrite Ex; symmetry; apply low8_of32A end
        | rewrite land255_modA; rewrite ?szwrap_low8A; reflexivity
        | rewrite land255_modA; rewrite ?Z.shiftr_div_pow2 by lia; reflexivity ].

Lemma gzr3b_blkS : forall regs m1 m Y (regs0 : bvmap 5 word),
  gzh_extra gzh <> None ->
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m -> R3REGSX regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_gzhead Y = G -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y + 3 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize ds * 4 -> 12 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize ds * 4 ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0xff0)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1224)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (gzr3b_stX gzh Y) /\ AF M /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp M)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [11; 12; 13; 14; 17]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FRf FRg FRgd FRp FRpd FRs FRsd HGA HKW HL.
  intros regs m1 m Y regs0 NEX HDI HAF HFR3 HR3 EG Hp0 Hp3 HPB12. open_r3 HR3.
  pose proof HGX as (G0 & G1 & G8 & Ct & Rt & Ctm & Rtm & Cos & Ce & Re & Cxl & Rxl & Cn & Rn & Cc & Rc & Chc & Rhc & Bx & Sn & Sc).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  open_rec HDI m1 m Y.
  apply (cell_mD ROM mem S p zp ds sp K m1 m Y) in Cos; [| exact HDI | apply (DA 20 4%nat); cbn; tauto | lia | cbn; lia].
  apply (cell_mD ROM mem S p zp ds sp K m1 m Y) in Ce; [| exact HDI | apply (DA 24 8%nat); cbn; tauto | lia | cbn; lia].
  apply (cell_mD ROM mem S p zp ds sp K m1 m Y) in Cxl; [| exact HDI | apply (DA 32 4%nat); cbn; tauto | lia | cbn; lia].
  clear Ct Ctm Cn Cc Chc Sn Sc.
  pose proof (Z.mod_pos_bound (gzh_os gzh) (2 ^ 32) ltac:(lia)) as Ros32.
  destruct (ex_intro (fun v => v = gzh_os gzh mod 2 ^ 32) _ eq_refl) as (os32 & Eos32).
  rewrite <- Eos32 in Cos, Ros32.
  pose proof HDI as (HB & HRZ & HS3). pose proof HRZ as (_ & _ & _ & _ & _ & _ & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _).
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40. pose proof (ds6a_pending_buf _ _ _ _ Hsc) as C16.
  pose proof (ds6a_gzheadD _ _ _ _ Hsc) as C56. rewrite EG in C56.
  unfold cell in C40, C16, C56, Cos, Ce, Cxl.
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _). unfold ds6_SIZE, zsl_SIZE in SSS, SST.
  pose proof (DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _).
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in A0, A1, A5, A6.
  unfold mapped, ds6_SIZE, dsl_SIZE in MF, MS, MP. unfold HIGHMEM_LO, DEFL_FR6a, ds6a_SIZE in *.
  open_fr3 HFR3.
  pose proof HL as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HPB1 _ _].
  (* both: the record pointer's alignment check (and .., 7; beqz) *)
  assert (GA7 : Z.land G 7 = 0).
  { change 7 with (Z.ones 3). rewrite Z.land_ones by (clear; lia). change (2 ^ 3) with 8. exact G8. }
  unfold gzr3b_stX. cbv zeta.
  pose (ox := gzh_extra gzh). assert (EX : gzh_extra gzh = ox) by reflexivity. clearbody ox.
  rewrite EX in Bx |- *. destruct ox as [ex|]; cbn in Bx.
  - destruct Bx as (E0 & E1 & _).

    let pins := r3_pins in
    run_genB_open pins 150%nat
      [true; true; true; true; true; true; true; true; true; true; true; true; true; true;
       false;
       true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true; true]
      [RVal (ELit 0); RVal (EAdd (EVar 32%nat) (ELit 56)); RVal (EVar 36%nat); RVal (ELit 0); RVal (ELit 0);
       RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880)); RVal (ELit 0);
       RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0);
       RVal (ELit 0); RVal (EVar 40%nat); RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 0); RVal (ELit 0)]
      [(36%nat, 2 ^ 64 - 80); (37%nat, 2 ^ 63); (38%nat, 2 ^ 63); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64);
       (41%nat, 2 ^ 32)]
      [G; ds_pending Y; p_pending_buf p; os32; E; gzh_extra_len gzh].
    6: (obF_acc; scm). 5: L1SymSplitE1.l1sx_cut_sok.
    21: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    20: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    19: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    18: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    17: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [scb_12] end).
    16: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    15: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    14: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    13: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    12: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    11: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    10: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    9: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    8: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    7: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    6: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    5: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end). 4: (L1SymSplitE1.l1sx_ob_fb; scm).
    3: (L1SymSplitE1.l1sx_ob_vb; scm). 2: (L1SymSplitE1.l1sx_ob_pins; scm). 1: L1SymSplitE1.l1sx_cut_sc.
    69: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    68: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [scb_8] end).
    67: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [scb_12] end).
    66: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [scb_12] end).
    65: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    64: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [scb_3] end).
    63: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [scb_2] end).
    62: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    61: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    60: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    59: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    58: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    57: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    56: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    55: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    54: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [scb_12] end).
    53: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [scb_12] end).
    52: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    51: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [scb_3] end).
    50: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    49: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    48: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    47: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [scb_12] end).
    46: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [scb_12] end).
    45: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    44: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [scb_12] end).
    43: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [scb_12] end).
    42: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    41: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    40: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [scb_12] end).
    39: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [scb_12] end).
    38: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    37: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    36: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [apb_1] end).
    35: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [apb_2] end).
    34: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    33: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    32: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [scb_12] end).
    31: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [scb_12] end).
    30: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    29: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    28: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [apb_5] end).
    27: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [apb_6] end).
    26: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [apb_7] end).
    25: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    24: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [scb_12] end).
    23: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [scb_12] end).
    22: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    21: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    20: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [scb_12] end).
    19: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    18: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [scb_3] end).
    17: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    16: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    15: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    14: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    13: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    12: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    11: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [scb_14] end).
    10: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    9: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    8: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    7: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    6: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    5: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    4: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    3: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    2: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => idtac end).
    1: (L1SymSplitE1.l1sx_go; match goal with | _ : regs_ok _ _ _ |- _ => idtac | |- _ => try solve [scb_12] end).
    all: lxor_close.
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-GZR3BE" g; fail end.
    exists R. eexists. split; [exact Hms|].
    split.
    { do 3 (eapply DI_put_byteD; first [ exact HA | reflexivity | low_byte | kit_side ]). exact HDI. }
    split; [af_chain; exact HAF|].
    split; [aparts; fr_chain; exact HFR3|].
    fr_weak Hfr.
  - (* the None case is excluded by the premise NEX *)
    exfalso; exact (NEX EX).
Qed.

End Walk.
End FXG.

(*                     (claim              ; planner                WRITTEN             ): D17b/DUA/Tr2/D6A/DGzA_U.v,
   the r2 port of         /       D17b/D6A/DGzA_U.v (md5             , replay-free by grep -c) through           's
   relabel_a1 + repath_a1 and my w9_fix pass, then the DGzA family's chain (         's              steps 3-5):
                 's               +               (RETARGET of the DKF image range and the image-shadow range to AddrA
   names / shadow_of; shadow_num before lia in acc_by and the FRis closers),          's                  (PROOF ONLY:
   keep_arith before Z.div_mod_to_equations) and                    (PROOF ONLY: disjunction-free lia first in gzsc /
   kit_side / in_zrf). Every other line is the relabelled 11-15 text.
   SPEED PASS (                 , PROOF ONLY,     ): lia_k (keep_arith first, the original lia as fallback) in the
   SLOW sentences at lines 942, 949, 953, 960, 964, 974, 999, 1000 of the published edition (15 lias, each closing its own subgoal). *)
(* reloc14 2b771e393aaa6bb2c2236eedb1fe7cb3 *)
(* unit-d            (ASan deflate() G3a, EXTRA_STATE;           /       ): [ex_stgA], ST_EX for DeflTopA.dparts_at:
   D_EXB (+0x10f4) against stg_ex gzh under P_EXA, to D_NAME with Q_HDRA, or Z_OK with output pending, through
   D6U/Defl6x_3.gzx_extra (gzx_extra_eq): no extra field (DGzA_9.exA_none); room for it (DGzA_A.exA_some, then
   DGzA_S.fin_run); else the first trip [t1_copy] (DGzA_B, DGzA_C / DGzA_D, DGzA_E) and        's inline
   flush_pending (DflA6a_U.ifp_extA r2, EXTRA's frame cells as FC) [t1_run], the pending test (DGzA_F), the re-entry
   (DGzA_J) and DGzA_T's loop [ex_preA], then the final copy or last_flush := -1. [fin_facts] the model's final copy.
   On DGzA_1's kit and the EXTRA head (                     ). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2 RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate DeflateGz LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DS6a DKBase6a TreesRod6a TreesApi6a TrApi6a DeflBlkApi6a DeflKit6a ShadowE1 ShadowSym Callee6a CalleeF6a CalleeFk6a DeflKitA6a TrSmallApiF6a DeflKitF6a DeflStgA DeflChainA_M DeflPreA DKitDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require KeepA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CkNullF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflApiF6a DGzA_R0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DGzA_9 DGzA_A DGzA_B DGzA_C DGzA_D DGzA_E DGzA_F DGzA_J DGzA_S DGzA_T.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkStmtF6a FlushPendF6a DeflIfpA FrameHeapA DeflBlkApiF6a DflA6a_U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkZF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Defl6x_2 Defl6x_3 Defl6x_T0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DGzA_1 DGzA_2.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
(*                     the library path written out (CkZF6a is required above; see DGzA_8) *)
Variable AHEAPa : ABase.alayout -> footprint -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate ->
  list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate) (LB : list ABase.ablock).
Local Abbreviation strm := (p_strm p).
Local Abbreviation SP := (sp - 336).
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K DEFL_FR6a.
Hypothesis HF : DKF RNG K S sp p zp ds.
(* the heap at any memory that agrees with deflate()'s entry memory outside its regions and keeps its cells (from
   the heap at entry by FrameHeapA.aheap_frame_a: every ZRF range is a client range) *)
Hypothesis HKM : forall m', agree_out (ZRF K S sp p zp ds) mem m' -> (forall x, mem x <> None -> m' x <> None) ->
  AHEAPa L RNG st LB m'.
(* the callees: crc32(0, Z_NULL, 0) (       's, asked       ), flush_pending's (FlushPendF6a); the instance's ROM keeps
   the memory invariant *)
Hypothesis CRCNF : crc32_null_run6aF.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis HROMI : forall m, ROM m -> Mem.mem_inv s6a_segs m.
(* the window under deflate()'s frame holds flush_pending's 96 bytes and __asan_memcpy's 4096 (and crc32's 144) *)
Hypothesis HKW : DEFL_FR6a + 96 + 4096 <= K.
Let HH : DKH ROM mem S p zp ds flush ra sp K DEFL_FR6a := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K DEFL_FR6a).
Local Abbreviation AF := (AF6a S p zp ds sp K DEFL_FR6a).
Local Abbreviation STMT := (dstg_stmtA ROM mem S p zp ds flush sp RNG K AHEAPa L st LB).
Local Abbreviation DREG := (dregA S p flush sp).

Let FRf : rng RNG (sp - K) K := ltac:(eapply FRfD; eassumption).
Let FRi : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) := ltac:(eapply FRiD; eassumption).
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
Let FRis : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) := ltac:(eapply FRisD; eassumption).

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

(* a spill read whose value is a shadow address: its bound goes through the division (       's DflA6a_1) *)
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
  | |- _ => side_closer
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
                | lazymatch goal with HB0 : 0 <= sp - 336, HB1 : sp - 336 + 336 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end ]);
  try assumption.

(* a model fact about the pending count across the header's setters *)
(*     (2) (         , proof only): disjunction-free lia first, every 11-15 branch kept after it *)
Local Ltac lia_k := first [ (keep_arith; lia) | lia ].
Local Ltac lia_nd0 := repeat match goal with H : _ \/ _ |- _ => clear H end; lia.
Local Ltac lia_nd := first [ lia_nd0 | lia ].
Local Ltac gzsc :=
  first [ reflexivity | (rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status; lia_nd0) | lia
        | rewrite ?DeflateSetters.pending_put_byte, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_status;
          lia
        | vm_compute; reflexivity ].

(* a store's range inside ZRF (the state, the pending buffer, the stream) *)
Local Ltac in_zrf :=
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; unfold ZRF, ds6_SIZE, zsl_SIZE; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; lia_nd.

(* the side goals of a kit lemma, by shape: the Section's hypotheses, the walk's own fact, the arithmetic *)
Local Ltac kit_side :=
  lazymatch goal with
  | |- DKHA _ _ _ _ _ _ _ _ _ _ _ => exact HA
  | |- DKF _ _ _ _ _ _ _ => exact HF
  | |- DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ => idtac
  | |- AF6a _ _ _ _ _ _ _ _ => idtac
  | |- FRMSD _ _ _ /\ _ => idtac
  | |- SPLD144 _ _ _ => idtac
  | |- forall x, _ <= x < _ -> in_franges _ x => in_zrf
  | |- _ <= _ \/ _ <= _ => rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia_nd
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
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.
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

(* the record is the stream's: gzhead = G at deflate()'s entry *)
Hypothesis HGd : ds_gzhead ds = G.

(* the EXTRA walks' stops: NAME's body, the final copy, the trip's pending test, the loop's re-entry, its head and
   exit, the shared Z_OK return, the epilogue, and the three callees *)
Definition dgCC : cfg :=
  CFG [] [] [EVar 1%nat]
      [(addr! (AddrA.f_deflate + 0x1620)); (addr! (AddrA.f_deflate + 0x14dc)); (addr! (AddrA.f_deflate + 0x1468));
       (addr! (AddrA.f_deflate + 0x1330)); (addr! (AddrA.f_deflate + 0x2484)); (addr! (AddrA.f_deflate + 0x259c));
       (addr! (AddrA.f_deflate + 0x22d8)); (addr! (AddrA.f_deflate + 0x236c)); (addr! (AddrA.f_deflate + 0x147c));
       (addr! (AddrA.f_deflate + 0x29f0)); (addr! (AddrA.f_deflate + 0x23c4)); (addr! (AddrA.f_deflate + 0x2444));
       AddrA.f___asan_memcpy; AddrA.f_crc32; AddrA.f__tr_flush_bits] [].

Local Ltac run_genC pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dgVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dgCC in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closerB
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

(** * Spills into deflate()'s own frame. zlib 1.4 (                  , a14.dis +0x10fc .. +0x2108): the EXTRA, NAME
    and COMMENT code keeps its temporaries at SP + 24 .. 88 and SP + 128 .. 144 (COMMENT also reuses SP + 144);
    SP + 32 (S + 76) and SP + 152 (S + 56) of SPLD176 are kept, so the window is [SP, SP + 32) U [SP + 40, SP + 96)
    U [SP + 128, SP + 152): the saved registers and the spill cells stay *)
Lemma frame_spillD : forall m (regs0 : bvmap 5 word) (a : Z) bs,
  FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m ->
  SP <= a ->
  (a + Z.of_nat (length bs) <= SP + 32 \/ (SP + 40 <= a /\ a + Z.of_nat (length bs) <= SP + 96)
   \/ (SP + 128 <= a /\ a + Z.of_nat (length bs) <= SP + 152)) ->
  FRMSD sp (wbytes m (zw a) bs) regs0 /\ SPLD S p flush sp (wbytes m (zw a) bs) /\ SPLD176 S sp (wbytes m (zw a) bs).
Proof.
  intros m regs0 a bs (HFRM & HSPL & H176) Ha0 Ha1.
  assert (HB : 336 <= sp < 2 ^ 63).
  { pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
    pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
    pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO, DEFL_FR6a in *. lia. }
  (* one 8-byte frame cell at SP + k, k a saved-register or spill slot, across a store into the spill area *)
  assert (KEEP : forall (k v : Z) m', cell s6a_segs m' (sp - DEFL_FR6a + k) 8 v ->
                   (k = 32 \/ 96 <= k <= 120 \/ 152 <= k <= 328) ->
                   cell s6a_segs (wbytes m' (zw a) bs) (sp - DEFL_FR6a + k) 8 v).
  { clear - HB Ha0 Ha1. intros k v m' Hc Hk. unfold DEFL_FR6a in *.
    apply cell_write_other; [exact Hc | lia | cbn; lia | lia | lia | cbn; lia]. }
  unfold FRMSD, SPLD, SPLD176 in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with |- _ /\ _ => split end;
    (apply KEEP; [eassumption | lia]).
Qed.

(* zlib 1.4: strm + 24 at SP + 144 (SPLD144) across the spills that miss it (EXTRA's and NAME's; COMMENT's reuse of
   SP + 144 at +0x1b40 is outside this window) *)
Lemma frame144_spillD : forall m (a : Z) bs,
  SPLD144 p sp m -> SP <= a ->
  (a + Z.of_nat (length bs) <= SP + 32 \/ (SP + 40 <= a /\ a + Z.of_nat (length bs) <= SP + 96)
   \/ (SP + 128 <= a /\ a + Z.of_nat (length bs) <= SP + 144)) ->
  SPLD144 p sp (wbytes m (zw a) bs).
Proof.
  intros m a bs H144 Ha0 Ha1.
  assert (HB : 336 <= sp < 2 ^ 63).
  { pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
    pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
    pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO, DEFL_FR6a in *. lia. }
  unfold SPLD144, DEFL_FR6a in *.
  apply cell_write_other; [exact H144 | lia | cbn; lia | lia | lia | cbn; lia].
Qed.

(** * DI across a store of s->pending / s->gzindex (DGzA_7's gzindex store, restated for the EXTRA files) *)
Lemma DI_st_pendingD : forall m1 m X v a, DI m1 m X -> a = S + 40 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_pending X v).
Proof. intros m1 m X v a HDI Ea. exact (DI_st_pending _ _ _ _ _ _ _ _ _ _ _ HH m1 m X v a HDI Ea). Qed.

Lemma dsl_upd_gzindexE : forall m' S' p' ds' v,
  dsl_scalars s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc m' S' p' ds' ->
  0 <= S' -> S' + dsl_SIZE <= 2 ^ 64 ->
  dsl_scalars s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc
    (wbytes m' (zw (S' + 64)) (Z_to_le_bytes 8 v)) S' p' (set_gzindex ds' v).
Proof.
  intros m' S' p' ds' v H HS0 HS1.
  exact (fields_write_field s6a_segs m' S' _ _ dsl_SIZE 8 64 8%nat v H eq_refl
           ltac:(vm_compute; reflexivity) dsl_layout_within HS0 HS1).
Qed.

Local Abbreviation BRmE := (BR s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc
                               (DeflKit6a.Fd S p zp ds sp K) mem S p (ds_lit_bufsize ds * 4)).
Local Ltac other9E A := apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.
Local Ltac scalar_headE UPD :=
  intros m s v HB; pose proof HB as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9);
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact B1|];
  split; [unfold ds6a_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B2|];
  split; [exact B3|];
  split; [dsred; other9E B4|];
  split; [dsred; exact B5|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact B6 | intros x Hx; apply (HFS_d S p zp ds sp K); cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact B7|]; split; [apply mapped_wbytes; exact B8|];
  intros x Hx; apply wbytes_grows; exact (B9 x Hx).

Lemma BR_st_gzindexE : forall m s v, BRmE m s -> BRmE (wbytes m (zw (S + 64)) (Z_to_le_bytes 8 v)) (set_gzindex s v).
Proof. scalar_headE dsl_upd_gzindexE. Qed.

Lemma DI_st_gzindexE : forall m1 m X v a, DI m1 m X -> a = S + 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_gzindex X v).
Proof.
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BR_st_gzindexE; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].
Qed.

(* DI across a run's stores, outermost first, chosen by the store's address (no backtracking: a mismatch fails at
   once): the state fields by their setters, deflate()'s frame by DI_st_topD (which moves the base memory with it;
   the goal's base memory is an evar) *)
Local Ltac di_peel HDI :=
  lazymatch goal with
  | |- DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ (wbytes _ (zw ?a) _) _ =>
      lazymatch a with
      | context [sp] =>
          eapply DI_st_topD; [exact HA | di_peel HDI | unfold DEFL_FR6a; lia
                             | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia ]
      | S + 8 => eapply DI_st_statusD; [exact HA | di_peel HDI | reflexivity]
      | S + 40 => eapply DI_st_pendingD; [di_peel HDI | reflexivity]
      | S + 64 => eapply DI_st_gzindexE; [di_peel HDI | reflexivity]
      | S + 76 => eapply DI_st_last_flushD; [exact HA | di_peel HDI | reflexivity]
      | p_strm p + 96 => eapply DI_st_adlerD; [exact HA | di_peel HDI | reflexivity | first [assumption | lia]]
      end
  | |- _ => exact HDI
  end.

(* the base memory's moves stay inside deflate()'s frame *)
Local Ltac ag_peel :=
  repeat (apply agree_out_wbytes;
          [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia
           | apply sub_franges_here; rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat];
             unfold DEFL_FR6a; lia]);
  apply agree_out_refl.

(* AF across the stores: the state / strm / buffers (AF_wbytes_ZD) and deflate()'s frame (AF_wbytes_topD) *)
Local Ltac af_peel HAF :=
  repeat first [ (eapply AF_wbytes_ZD; kit_side)
               | (eapply AF_wbytes_topD; [exact HA | | unfold DEFL_FR6a; lia
                                          | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia]) ];
  exact HAF.

(* the frame cells across the stores: outside the frame (frame_keep3D), or a spill (frame_spillD) *)
Local Ltac fr_peel HFR :=
  repeat first [ (eapply frame_keep3D; kit_side)
               | (apply frame_spillD; [| lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat]; lia]) ];
  exact HFR.

Local Ltac splits_and := repeat match goal with |- _ /\ _ => split end.

(* a spill cell (SP + k in the spill area) across a store outside the stack window or into another slot *)
Lemma spill_keepD : forall m (k v b : Z) bs,
  cell s6a_segs m (sp - 336 + k) 8 v -> 0 <= k -> k + 8 <= 160 -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (b + Z.of_nat (length bs) <= sp - K \/ sp <= b \/ b + Z.of_nat (length bs) <= sp - 336 + k \/ sp - 336 + k + 8 <= b) ->
  cell s6a_segs (wbytes m (zw b) bs) (sp - 336 + k) 8 v.
Proof.
  intros m k v b bs Hc Hk0 Hk1 Hb0 Hb1 Hd.
  assert (HB : 336 < K /\ K <= sp /\ sp <= 2 ^ 47).
  { pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
    pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
    clear - Hsp HFK HHI. unfold DEFL_FR6a, HIGHMEM_LO in *. lia. }
  clear - Hc Hk0 Hk1 Hb0 Hb1 Hd HB.
  apply cell_write_other; [exact Hc | lia | cbn; lia | lia | lia | cbn; lia].
Qed.

(* a spill cell across a run's stores, outermost first: the store at its address, or one apart from it; every
   arithmetic side goal on the one fact SAP alone (in a stage's full context lia crawls: 40 such goals took over
   400 s); at the bottom, the folded cell of the same address and value *)
Local Ltac sp_peel SAP :=
  repeat (lazymatch goal with
          | |- cell _ (wbytes _ (zw _) _) _ _ _ =>
              first [ apply cell_write_same_at; [reflexivity | clear - SAP; lia | cbn; clear - SAP; lia]
                    | apply cell_write_same_eqD;
                      [reflexivity | first [reflexivity | clear - SAP; lia] | clear - SAP; lia | cbn; clear - SAP; lia]
                    | apply cell_write_same_eqD;
                      [clear - SAP; lia | first [reflexivity | clear - SAP; lia] | clear - SAP; lia | cbn; clear - SAP; lia]
                    | apply spill_keepD;
                      [ | clear - SAP; lia | clear - SAP; lia | clear - SAP; lia
                      | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat length]; clear - SAP; lia
                      | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat length]; clear - SAP; lia ] ]
          end);
  try lazymatch goal with |- cell _ ?m ?a _ ?v => match goal with H : cell _ m a _ v |- _ => exact H end end.

(* SAP: the frame against the state and the stream *)
Local Ltac mk_sap SAP Hsp HS Hstrm HHI HFK :=
  let A01 := fresh "A01" in let A06 := fresh "A06" in
  apartF 0%nat 1%nat A01; apartF 0%nat 6%nat A06;
  assert (SAP : 336 < K /\ K <= sp /\ sp <= 2 ^ 47 /\ 0 <= S /\ S + 5968 <= 2 ^ 63
                /\ 0 <= p_strm p /\ p_strm p + 112 <= 2 ^ 63
                /\ (S + 5968 <= sp - K \/ sp - K + K <= S) /\ (p_strm p + 112 <= sp - K \/ sp - K + K <= p_strm p))
    by (clear - Hsp HS Hstrm HHI HFK A01 A06; unfold DEFL_FR6a, HIGHMEM_LO in *; lia);
  clear A01 A06.
Local Abbreviation EXSP0 := (DGzA_9.EXSP0 S sp).
Local Abbreviation EXSP1 := (DGzA_9.EXSP1 S sp).
Local Abbreviation EXSP2 := (DGzA_9.EXSP2 S p sp).
Local Abbreviation EXSPL := (DGzA_J.EXSPL S p sp).
Local Abbreviation EXSP2a := (DGzA_9.EXSP2a p sp).
Hypothesis CRCF : CkStmtF6a.crc32_run6aF.
(* zlib 1.4: HCRC_UPDATE calls crc32_z (            's              ) *)
Hypothesis CRCZF : CkZF6a.crc32_z_run6aF.
(* the two inline flush_pending copies take these, as        's stages do *)
Variable CI : list (Z * Z).
Hypothesis HFRAME : FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis HATOP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.ATOP + 4096 + K <= sp.
Hypothesis HLIVE : DeflBlkApiF6a.lz_live LB S p zp ds.

(* the pieces at this Section *)
Local Abbreviation exA_noneS := (DGzA_9.exA_none ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation exA_someS := (DGzA_A.exA_some ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation call_mcxES :=
  (DGzA_B.call_mcxE ROM mem S p zp ds flush ra sp RNG K L HA HF AMEMCPY HKW G E N C gzh HGX HGA HGS).
Local Abbreviation call_crcBDS := (DGzA_B.call_crcBD ROM mem S p zp ds flush ra sp RNG K HA HF HROMI HKW G CRCZF).
Local Abbreviation t1a_crcBS := (DGzA_C.t1a_crcB ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation t1a_skip0S :=
  (DGzA_D.t1a_skip0 ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation t1a_skipNS :=
  (DGzA_D.t1a_skipN ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation t1c_blkS := (DGzA_E.t1c_blk ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation exA_retS := (DGzA_F.exA_ret ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation exA_retES := (DGzA_F.exA_retE ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation exA_re0S := (DGzA_F.exA_re0 ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation l0_blkS := (DGzA_J.l0_blk ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation fin_runLS :=
  (DGzA_S.fin_runL ROM mem S p zp ds flush ra sp RNG K L HA HF AMEMCPY HROMI HKW G E N C gzh HGX HGA HGS CRCZF).
Local Abbreviation loop_runS :=
  (DGzA_T.loop_run ROM mem S p zp ds flush ra sp RNG K AHEAPa L st LB HA HF HKM TFBITS AMEMCPY HROMI HKW
     G E N C gzh HGX HGA HGS CRCZF CI HFRAME HATOP HLIVE).
Local Abbreviation trip_factsS := (DGzA_T.trip_facts ROM mem S p zp ds flush ra sp K HA G E N C gzh HGX).
Local Abbreviation frame_cellDTS := (DGzA_T.frame_cellDT ROM mem S p zp ds flush ra sp K HA HKW G HATOP).
Local Abbreviation ifpXS :=
  (DflA6a_U.ifp_extA ROM mem S p zp ds flush ra sp RNG K HA HF TFBITS AMEMCPY AHEAPa L st LB CI HFRAME HATOP HLIVE HKW).
Local Abbreviation frame_DI2S := (frame_DI2D ROM mem S p zp ds flush ra sp K HA).
Local Abbreviation frame144_DI2S := (frame144_DI2D ROM mem S p zp ds flush ra sp K HA).
Local Abbreviation exA_res_post := (DGzA_T.exA_res_post S p ds sp G).

(* a register back through the runs' kept-register facts, to the fact that set it *)
Local Ltac chase :=
  repeat match goal with
         | H : forall r : reg, reg_in r _ = false -> getr ?A r = getr ?B r |- getr ?A ?c = _ =>
             rewrite (H c eq_refl)
         end.
Local Ltac kreg := chase; assumption.
Local Ltac kregH H := chase; first [ assumption | apply H; cbn [dreg_of app In]; tauto ].
(* a kept-register fact over a list from a run's narrower one *)
Local Ltac frx Hfr := rewrite (Hfr _ ltac:(eapply reg_in_sub; [| eassumption]; reflexivity)).
(* the model's setters under the fields EXTRA reads *)
Local Ltac dss :=
  rewrite ?DeflateSetters.pending_set_gzindex, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_pending,
    ?DeflateSetters.pending_set_status, ?DeflateSetters.pending_buf_size_set_gzindex,
    ?DeflateSetters.pending_buf_size_set_strm, ?DeflateSetters.pending_buf_size_set_pending,
    ?DeflateSetters.gzhead_set_gzindex, ?DeflateSetters.gzhead_set_strm, ?DeflateSetters.gzhead_set_pending,
    ?DeflateSetters.gzhead_set_status, ?DeflateSetters.gzindex_set_gzindex, ?DeflateSetters.gzindex_set_strm,
    ?DeflateSetters.gzindex_set_pending, ?DeflateSetters.gzindex_set_status, ?DeflateSetters.strm_set_gzindex,
    ?DeflateSetters.strm_set_pending.

(* zlib 1.4: EXSP0 (four cells), EXSP1 (three), EXSP2 (two), EXSP2a (one) and SPLD144 across a callee's run *)
Lemma EXSP01_DIDU : forall m1 m m' X X' lft c, DI m1 m X -> DI m1 m' X' ->
  EXSP0 m /\ EXSP1 m lft c -> EXSP0 m' /\ EXSP1 m' lft c.
Proof.
  intros m1 m m' X X' lft c H1 H2 ((Q1 & Q2 & Q3 & Q4) & (Q5 & Q6 & Q7)).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold HIGHMEM_LO, DEFL_FR6a in *.
  unfold DGzA_9.EXSP0, DGzA_9.EXSP1.
  repeat match goal with |- _ /\ _ => split end;
    (eapply frame_cellDTS; [exact H1 | exact H2 | lia | cbn; lia | eassumption]).
Qed.

Lemma EXSP2a_DIDU : forall m1 m m' X X', DI m1 m X -> DI m1 m' X' -> EXSP2a m -> EXSP2a m'.
Proof.
  intros m1 m m' X X' H1 H2 Q9.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold HIGHMEM_LO, DEFL_FR6a in *.
  unfold DGzA_9.EXSP2a in *.
  eapply frame_cellDTS; [exact H1 | exact H2 | lia | cbn; lia | eassumption].
Qed.

(** * flush_pending's premise from the HI facts (       's DflA6a_S.fp_preA_HI) *)
Lemma fp_preA_HIu : forall X, Defl6x_2.HI X -> 0 <= ds_pending X <= ds_lit_bufsize ds * 4 ->
  ds_lit_bufsize ds * 4 < 2 ^ 31 -> FlushPendF6a.fp_preA ds X.
Proof.
  intros X (B1 & B2 & Po & Av & Tt) Hp HPb. unfold FlushPendF6a.fp_preA. cbv zeta. rewrite (Defl6x_2.tfb_id X B1).
  destruct (FlushPendF6a.fp_len_equa X ltac:(lia) ltac:(lia)) as (_ & F1 & _).
  unfold BINV. repeat split; lia.
Qed.

(** * The first trip's frame cells, as        's ifp_extA r2 carries them (FC). zlib 1.4: every one off the
    flush's spill at SP + 40 *)
Definition FCX (lft c : Z) (m : word -> option byte) : Prop :=
  SPLD176 S sp m /\ EXSP0 m /\ EXSP1 m lft c /\ EXSP2 m /\ SPLD144 p sp m.

Lemma FCXk : forall lft c m M,
  (forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> (a + Z.of_nat w <= SP + 40 \/ SP + 48 <= a) ->
     cell s6a_segs m a w v -> cell s6a_segs M a w v) ->
  FCX lft c m -> FCX lft c M.
Proof.
  intros lft c m M T ((H176a & H176b) & (Q1 & Q2 & Q3 & Q4) & (Q5 & Q6 & Q7) & (Q9 & Q10) & Q11).
  unfold FCX, SPLD176, DGzA_9.EXSP0, DGzA_9.EXSP1, DGzA_9.EXSP2, SPLD144 in *. unfold DEFL_FR6a in *.
  repeat match goal with |- _ /\ _ => split end; (apply T; [lia | cbn; lia | cbn; lia | assumption]).
Qed.

Definition T1_CLOB : list reg :=
  [1; 5; 6; 7; 9; 10; 11; 12; 13; 14; 15; 16; 17; 19; 22; 24; 26; 28; 29; 30; 31]%bv.
(* zlib 1.4: the first trip keeps s11 (left); EXTRA's body as a whole sets it (exA_some, the loop) *)
Definition T1R_CLOB : list reg :=
  [1; 5; 6; 7; 9; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 21; 22; 24; 25; 26; 28; 29; 30; 31]%bv.
Definition EXP_CLOB : list reg :=
  [1; 5; 6; 7; 9; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 21; 22; 24; 25; 26; 27; 28; 29; 30; 31]%bv.

(** * The first trip's copy (pending = beg, left > room), from exA_some's __asan_memcpy call to its inline
    flush_pending (+0x1324): the copy fills the buffer; with a header crc and something copied, crc32 over it
    (DGzA_C, DGzA_B, DGzA_E), else not (DGzA_D); gzindex += the copy. zlib 1.4: to +0x1330, crc32_z; the copy is
    at SP + 24 (EXSP1), left stays in s11 *)
Lemma t1_copy : forall regs m1 m X (regs0 : bvmap 5 word) l lft,
  DI m1 m X -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m -> SPLD144 p sp m ->
  EXSP0 m -> EXSP1 m lft (ds_pending_buf_size X - ds_pending X) ->
  getr regs 1 = ((waddr! (AddrA.f_deflate + 0x1244)) : word) ->
  getr regs 10 = zw (p_pending_buf p + ds_pending X) -> getr regs 11 = zw (E + ds_gzindex X) ->
  getr regs 12 = zw (ds_pending_buf_size X - ds_pending X) ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 19 = zw (S + 56) -> getr regs 9 = zw (S + 24) ->
  getr regs 25 = zw (S + 40) -> getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) -> getr regs 20 = zw (ds_pending X) ->
  getr regs 8 = zw ((p_strm p + 56) / 2 ^ 3 + 2147450880) -> getr regs 24 = zw (p_strm p + 24) ->
  getr regs 26 = zw (p_strm p + 32) ->
  ds_gzhead X = G -> gzh_extra gzh = Some l -> Defl6x_2.SI ds X (ds_pending X) -> 0 <= ds_gzindex X ->
  ds_gzindex X + lft = Z.land (gzh_extra_len gzh) 65535 -> ds_pending_buf_size X < ds_pending X + lft ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f___asan_memcpy) : word) m s6a_rom)
      (mkst R ((waddr! (AddrA.f_deflate + 0x1330)) : word) M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] m1 m1'
    /\ DI m1' M (Defl6x_3.ex_trip gzh X (ds_pending X)) /\ AF M
    /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M) /\ SPLD144 p sp M
    /\ EXSP0 M /\ EXSP1 M lft (ds_pending_buf_size X - ds_pending X) /\ EXSP2 M
    /\ getr R 24 = zw (p_strm p + 24) /\ getr R 26 = zw (p_strm p + 32)
    /\ (forall r : reg, reg_in r T1_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X regs0 l lft HDI HAF HFR3 H144 HX0 HX1 P1 P10 P11 P12 P2 P18 P19 P9 P25 P22 P20 P8 P24 P26
    EG EX HSI Hg0 Hgl Hlt.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (wf_lbs _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH)) as Wlbs.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (DGzA_9.land65535A (gzh_extra_len gzh)) as LXL.
  pose proof (Z.mod_pos_bound (gzh_extra_len gzh) (2 ^ 16) ltac:(lia)) as LXB.
  pose proof HGX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & _).
  rewrite EX in Bx. destruct Bx as (_ & _ & _ & Bs).
  (* __asan_memcpy(pending_buf + pending, extra + gzindex, pending_buf_size - pending) *)
  destruct (call_mcxES regs m1 m X l (Z.to_nat (ds_pending_buf_size X - ds_pending X))
              ((waddr! (AddrA.f_deflate + 0x1244)) : word)
              HDI HAF ltac:(apply ret_ok_even; reflexivity) EX Hg0 ltac:(lia) ltac:(lia) ltac:(lia) P1 P2 P10 P11
              ltac:(rewrite Z2Nat.id by lia; exact P12))
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & Hag2 & B2 & Hfr2).
  rewrite Z2Nat.id in HDI2 by lia.
  pose proof (Defl6x_3.SI_cx ds gzh l X (ds_pending X) (ds_pending_buf_size X - ds_pending X) EX HSI Bs Hg0
                ltac:(lia) ltac:(lia) ltac:(lia)) as SIx.
  replace (ds_pending X + (ds_pending_buf_size X - ds_pending X)) with (ds_pending_buf_size X) in SIx by lia.
  pose proof (frame_DI2S m1 m M2 X _ regs0 HDI HDI2 HFR3) as HFR2.
  pose proof (frame144_DI2S m1 m M2 X _ HDI HDI2 H144) as H1442.
  destruct (EXSP01_DIDU m1 m M2 X _ lft _ HDI HDI2 (conj HX0 HX1)) as (HX02 & HX12).
  set (Y2 := copy_extra gzh X (ds_pending_buf_size X - ds_pending X)) in *.
  assert (K2 : ds_pending_buf_size Y2 = ds_pending_buf_size X /\ ds_gzindex Y2 = ds_gzindex X /\ ds_gzhead Y2 = G
               /\ ds_strm Y2 = ds_strm X /\ ds_pending Y2 = ds_pending X)
    by (subst Y2; unfold copy_extra; dsred; repeat split; assumption || reflexivity).
  destruct K2 as (K2b & K2g & K2h & K2s & K2p).
  rewrite <- K2b in SIx.
  set (Y3 := set_pending Y2 (ds_pending_buf_size Y2)) in *.
  pose proof SIx as (HY3 & _ & _ & _ & Had3 & Hby3 & _).
  assert (EP3 : ds_pending Y3 = ds_pending_buf_size X) by (subst Y3; dss; exact K2b).
  assert (EG3 : ds_gzindex Y3 = ds_gzindex X) by (subst Y3; dss; exact K2g).
  destruct (Z.eq_dec (gzh_hcrc gzh) 0) as [H0|H0].
  - (* no header crc *)
    destruct (t1a_skip0S R2 m1 M2 Y2 regs0 lft (ds_pending_buf_size X - ds_pending X) HDI2 HAF2 HFR2 H1442 HX02 HX12 B2
                ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(rewrite K2p; kreg) ltac:(kreg)
                K2h ltac:(rewrite K2p, K2b; lia) ltac:(rewrite K2b; lia) ltac:(rewrite K2g; lia) ltac:(lia) H0)
      as (R3 & M3 & m1a & Hms3 & Hag3 & HDI3 & HAF3 & HFR33 & H1443 & HX03 & HX13 & HX23 & Hfr3).
    assert (ET : Defl6x_3.ex_trip gzh X (ds_pending X)
                 = set_gzindex (set_pending Y2 (ds_pending_buf_size Y2))
                     (ds_gzindex Y2 + (ds_pending_buf_size X - ds_pending X))).
    { unfold Defl6x_3.ex_trip. cbv zeta. rewrite (Defl6x_3.wrap32_small (ds_pending_buf_size X - ds_pending X)) by lia.
      unfold hcrc_update. rewrite H0, Z.eqb_refl. cbn [negb andb]. rewrite DeflateSetters.gzindex_set_pending.
      reflexivity. }
    rewrite <- ET in HDI3.
    exists R3, M3, m1a.
    split; [eapply mstepsF_trans; [exact Hms2 | exact Hms3]|]. split; [exact Hag3|]. split; [exact HDI3|].
    split; [exact HAF3|]. split; [exact HFR33|]. split; [exact H1443|].
    split; [exact HX03|]. split; [exact HX13|]. split; [exact HX23|].
    split; [kreg|]. split; [kreg|].
    intros r Hr. frx Hfr3. frx Hfr2. reflexivity.
  - destruct (Z.eq_dec (ds_pending X) (ds_pending_buf_size X)) as [Pe|Pn].
    + (* a header crc, but nothing copied: no crc32 *)
      destruct (t1a_skipNS R2 m1 M2 Y2 regs0 lft (ds_pending_buf_size X - ds_pending X) HDI2 HAF2 HFR2 H1442 HX02 HX12
                  B2 ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(rewrite K2p; kreg) ltac:(kreg)
                  K2h ltac:(rewrite K2p; lia) ltac:(rewrite K2p, K2b; exact Pe) ltac:(rewrite K2b; lia)
                  ltac:(rewrite K2g; lia) ltac:(lia) H0)
        as (R3 & M3 & m1a & Hms3 & Hag3 & HDI3 & HAF3 & HFR33 & H1443 & HX03 & HX13 & HX23 & Hfr3).
      assert (ET : Defl6x_3.ex_trip gzh X (ds_pending X)
                   = set_gzindex (set_pending Y2 (ds_pending_buf_size Y2))
                       (ds_gzindex Y2 + (ds_pending_buf_size X - ds_pending X))).
      { unfold Defl6x_3.ex_trip. cbv zeta.
        rewrite (Defl6x_3.wrap32_small (ds_pending_buf_size X - ds_pending X)) by lia.
        change (copy_extra gzh X (ds_pending_buf_size X - ds_pending X)) with Y2.
        unfold hcrc_update. rewrite (proj2 (Z.eqb_neq _ _) H0), DeflateSetters.pending_set_pending, K2b,
          (proj2 (Z.ltb_ge (ds_pending X) (ds_pending_buf_size X)) ltac:(lia)).
        cbn [negb andb]. rewrite DeflateSetters.gzindex_set_pending. reflexivity. }
      rewrite <- ET in HDI3.
      exists R3, M3, m1a.
      split; [eapply mstepsF_trans; [exact Hms2 | exact Hms3]|]. split; [exact Hag3|]. split; [exact HDI3|].
      split; [exact HAF3|]. split; [exact HFR33|]. split; [exact H1443|].
      split; [exact HX03|]. split; [exact HX13|]. split; [exact HX23|].
      split; [kreg|]. split; [kreg|].
      intros r Hr. frx Hfr3. frx Hfr2. reflexivity.
    + (* a header crc over the copied bytes *)
      destruct (t1a_crcBS R2 m1 M2 Y2 regs0 lft (ds_pending_buf_size X - ds_pending X) HDI2 HAF2 HFR2 H1442 HX02 HX12
                  B2 ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(rewrite K2p; kreg)
                  K2h ltac:(rewrite K2p, K2b; lia) ltac:(rewrite K2b; lia) ltac:(rewrite K2g; lia) ltac:(lia)
                  ltac:(rewrite K2s; exact Had) H0)
        as (R3 & M3 & m1a & Hms3 & Hag3 & HDI3 & HAF3 & HFR33 & H1443 & HX03 & HX13 & HX2a3 & C1 & C10 & C11 & C12
            & C9 & C22 & C19 & Hfr3).
      rewrite K2p in C11. rewrite K2b, K2p in C12.
      destruct (call_crcBDS R3 m1a M3 Y3 (ds_pending X) ((waddr! (AddrA.f_deflate + 0x12e0)) : word) HDI3 HAF3
                  ltac:(apply ret_ok_even; reflexivity) C1 ltac:(kreg) ltac:(subst Y3; dss; exact C10) C11
                  ltac:(rewrite EP3; exact C12) ltac:(rewrite EP3; lia) ltac:(rewrite EP3; lia) Had3
                  ltac:(intros i Hi; apply Hby3; lia))
        as (R4 & M4 & Hms4 & HDI4 & HAF4 & Hag4 & D10 & D2 & Hfr4).
      pose proof (frame_DI2S m1a M3 M4 Y3 Y3 regs0 HDI3 HDI4 HFR33) as HFR4.
      pose proof (frame144_DI2S m1a M3 M4 Y3 Y3 HDI3 HDI4 H1443) as H1444.
      destruct (EXSP01_DIDU m1a M3 M4 Y3 Y3 lft _ HDI3 HDI4 (conj HX03 HX13)) as (HX04 & HX14).
      pose proof (EXSP2a_DIDU m1a M3 M4 Y3 Y3 HDI3 HDI4 HX2a3) as HX2a4.
      set (v := crc32_upd (cs_adler (ds_strm Y3)) (arr_slice (ds_pending_buf Y3) (ds_pending X) (ds_pending Y3 - ds_pending X)))
        in *.
      assert (Hv : 0 <= v < 2 ^ 64).
      { assert (Rv : 0 <= v < 2 ^ 32).
        { subst v. apply crc32_upd_range. intros b Hb'. eapply arr_slice_In; [| exact Hb']. intros i Hi. apply Hby3. lia. }
        lia. }
      destruct (t1c_blkS R4 m1a M4 Y3 regs0 lft (ds_pending_buf_size X - ds_pending X) v HDI4 HAF4 HFR4 H1444 HX04 HX14
                  HX2a4 D2 ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg) D10 ltac:(kreg) Hv ltac:(rewrite EG3; lia)
                  ltac:(lia))
        as (R5 & M5 & m1b & Hms5 & Hag5 & HDI5 & HAF5 & HFR55 & H1445 & HX05 & HX15 & HX25 & E9 & E24 & E26 & Hfr5).
      assert (ET : Defl6x_3.ex_trip gzh X (ds_pending X)
                   = set_gzindex (set_strm Y3 (cset_adler (ds_strm Y3) v))
                       (ds_gzindex Y3 + (ds_pending_buf_size X - ds_pending X))).
      { unfold Defl6x_3.ex_trip. cbv zeta.
        rewrite (Defl6x_3.wrap32_small (ds_pending_buf_size X - ds_pending X)) by lia.
        change (copy_extra gzh X (ds_pending_buf_size X - ds_pending X)) with Y2.
        change (set_pending Y2 (ds_pending_buf_size Y2)) with Y3.
        unfold hcrc_update. rewrite (proj2 (Z.eqb_neq _ _) H0), (proj2 (Z.ltb_lt (ds_pending X) (ds_pending Y3)) ltac:(lia)).
        cbn [negb andb]. unfold crc_pending. rewrite DeflateSetters.gzindex_set_strm. reflexivity. }
      rewrite <- ET in HDI5.
      exists R5, M5, m1b.
      split; [eapply mstepsF_trans; [exact Hms2|]; eapply mstepsF_trans; [exact Hms3|];
              eapply mstepsF_trans; [exact Hms4 | exact Hms5]|].
      split; [eapply agree_out_trans; [exact Hag3 | exact Hag5]|]. split; [exact HDI5|].
      split; [exact HAF5|]. split; [exact HFR55|]. split; [exact H1445|].
      split; [exact HX05|]. split; [exact HX15|]. split; [exact HX25|].
      split; [exact E24|]. split; [exact E26|].
      intros r Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. reflexivity.
Qed.

(** * The first trip whole: the copy, then        's inline flush_pending (DflA6a_U.ifp_extA r2, +0x1324 ->
    +0x1468) with EXTRA's frame cells as its FC. zlib 1.4: +0x1330 -> +0x145c; the flush puts &strm->total_out at
    SP + 40 *)
Lemma t1_run : forall regs m1 m X (regs0 : bvmap 5 word) l lft,
  DI m1 m X -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m -> SPLD144 p sp m ->
  EXSP0 m -> EXSP1 m lft (ds_pending_buf_size X - ds_pending X) ->
  getr regs 1 = ((waddr! (AddrA.f_deflate + 0x1244)) : word) ->
  getr regs 10 = zw (p_pending_buf p + ds_pending X) -> getr regs 11 = zw (E + ds_gzindex X) ->
  getr regs 12 = zw (ds_pending_buf_size X - ds_pending X) ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 19 = zw (S + 56) -> getr regs 9 = zw (S + 24) ->
  getr regs 25 = zw (S + 40) -> getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) -> getr regs 20 = zw (ds_pending X) ->
  getr regs 8 = zw ((p_strm p + 56) / 2 ^ 3 + 2147450880) -> getr regs 24 = zw (p_strm p + 24) ->
  getr regs 26 = zw (p_strm p + 32) -> getr regs 23 = zw (p_strm p + 56) ->
  ds_gzhead X = G -> gzh_extra gzh = Some l -> Defl6x_2.SI ds X (ds_pending X) -> 0 <= ds_gzindex X ->
  ds_gzindex X + lft = Z.land (gzh_extra_len gzh) 65535 -> ds_pending_buf_size X < ds_pending X + lft ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f___asan_memcpy) : word) m s6a_rom)
      (mkst R ((waddr! (AddrA.f_deflate + 0x145c)) : word) M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] m1 m1'
    /\ DI m1' M (flush_pending (Defl6x_3.ex_trip gzh X (ds_pending X))) /\ AF M
    /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M) /\ SPLD144 p sp M
    /\ EXSP0 M /\ EXSP1 M lft (ds_pending_buf_size X - ds_pending X) /\ EXSP2 M
    /\ cell s6a_segs M (SP + 40) 8 (p_strm p + 40)
    /\ (forall r : reg, reg_in r T1R_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X regs0 l lft HDI HAF HFR3 H144 HX0 HX1 P1 P10 P11 P12 P2 P18 P19 P9 P25 P22 P20 P8 P24 P26 P23
    EG EX HSI Hg0 Hgl Hlt.
  pose proof (wf_lbs _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH)) as Wlbs.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  destruct (t1_copy regs m1 m X regs0 l lft HDI HAF HFR3 H144 HX0 HX1 P1 P10 P11 P12 P2 P18 P19 P9 P25 P22 P20 P8 P24 P26
              EG EX HSI Hg0 Hgl Hlt)
    as (R1 & M1 & m1a & Hms1 & Hag1 & HDI1 & HAF1 & HFR1 & H1441 & HX01 & HX11 & HX21 & Q24 & Q26 & Hfr1).
  pose proof (trip_factsS X l EX HSI Hg0 ltac:(lia)) as (SIt & Ept & _).
  pose proof SIt as (HYt & _).
  assert (HHP1 : AHEAPa L RNG st LB M1) by (eapply DI_heapD; [exact HKM | exact HDI1]).
  assert (PRE1 : DflA6a_U.EXT_PRE p (FCX lft (ds_pending_buf_size X - ds_pending X)) R1 M1).
  { unfold DflA6a_U.EXT_PRE, FCX. split; [kreg|]. split; [kreg|]. split; [exact Q26|]. split; [exact Q24|].
    split; [exact (proj2 (proj2 HFR1))|]. split; [exact HX01|]. split; [exact HX11|]. split; [exact HX21 | exact H1441]. }
  destruct (ifpXS (FCX lft (ds_pending_buf_size X - ds_pending X)) (FCXk lft (ds_pending_buf_size X - ds_pending X))
              R1 regs0 m1a M1 (Defl6x_3.ex_trip gzh X (ds_pending X)) HDI1 HAF1 (proj1 HFR1) (proj1 (proj2 HFR1)) HHP1
              ltac:(kreg) PRE1 (fp_preA_HIu _ HYt ltac:(lia) ltac:(lia)))
    as (R2 & M2 & m1b & Hms2 & Hag2 & HDI2 & HAF2 & HFRM2 & HSPL2 & _ & Hfr2
        & (O21 & O9 & O25 & O40 & (O176 & OX0 & OX1 & OX2 & O144))).
  exists R2, M2, m1b.
  split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
  split; [eapply agree_out_trans; [exact Hag1|];
          eapply agree_out_weaken; [exact Hag2 | intros x Hx; cbn [in_franges] in Hx |- *; tauto]|].
  split; [exact HDI2|]. split; [exact HAF2|]. split; [exact (conj HFRM2 (conj HSPL2 O176))|]. split; [exact O144|].
  split; [exact OX0|]. split; [exact OX1|]. split; [exact OX2|]. split; [exact O40|].
  intros r Hr. frx Hfr2. frx Hfr1. reflexivity.
Qed.

(** * EXTRA's body with an extra field, from +0x10f4 to where the copy loop leaves (DGzA_T.exA_res_pc), against
    Defl6x_3.extra_loopm as gzx_extra runs it (U's Defl6x_3.ex_pre). zlib 1.4: from +0x1104; the fit path and the
    loop's exits both reach the final copy at +0x14d8 *)
Lemma ex_preA : forall regs m1 m X (regs0 : bvmap 5 word) l,
  DI m1 m X -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m -> SPLD144 p sp m ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 27 = zw S -> getr regs 19 = zw (S + 56) ->
  getr regs 25 = zw (S + 40) -> getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) ->
  getr regs 8 = zw ((p_strm p + 56) / 2 ^ 3 + 2147450880) -> getr regs 23 = zw (p_strm p + 56) ->
  getr regs 24 = zw (p_strm p + 24) -> getr regs 26 = zw (p_strm p + 32) ->
  ds_gzhead X = G -> gzh_extra gzh = Some l -> Defl6x_2.SI ds X (ds_pending X) ->
  0 <= ds_gzindex X <= Z.land (gzh_extra_len gzh) 65535 ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x1104)) : word) m s6a_rom)
      (mkst R (DGzA_T.exA_res_pc
                 (Defl6x_3.extra_loopm (Datatypes.S (Datatypes.S (Z.to_nat (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex X))))
                    gzh X (ds_pending X) (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex X))) M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] m1 m1'
    /\ DI m1' M (DGzA_T.exA_res_st
                   (Defl6x_3.extra_loopm (Datatypes.S (Datatypes.S (Z.to_nat (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex X))))
                      gzh X (ds_pending X) (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex X)))
    /\ AF M /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M)
    /\ exA_res_post (Z.land (gzh_extra_len gzh) 65535) R M
         (Defl6x_3.extra_loopm (Datatypes.S (Datatypes.S (Z.to_nat (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex X))))
            gzh X (ds_pending X) (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex X))
    /\ (forall r : reg, reg_in r EXP_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X regs0 l HDI HAF HFR3 H144 P2 P18 P27 P19 P25 P22 P8 P23 P24 P26 EG EX HSI Hgz.
  pose proof (wf_lbs _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH)) as Wlbs.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (DGzA_9.land65535A (gzh_extra_len gzh)) as LXL.
  pose proof (Z.mod_pos_bound (gzh_extra_len gzh) (2 ^ 16) ltac:(lia)) as LXB.
  remember (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex X) as lft eqn:Hlft.
  destruct (exA_someS regs m1 m X regs0 l lft HDI HAF HFR3 H144 P2 P18 P27 P19 P25 P22 EG EX ltac:(lia) ltac:(lia) Hgz
              Hlft)
    as (R1 & M1 & m1a & Hms1 & Hag1 & HDI1 & HAF1 & HFR1 & H1441 & HX01 & A20 & A27 & A9 & Atr & Afit & Hfr1).
  unfold DGzA_A.exA_some_pc in Hms1.
  destruct (Z_lt_le_dec (ds_pending_buf_size X) (ds_pending X + lft)) as [Lt|Ge].
  2: { (* room for the whole field: the final copy *)
       rewrite (proj2 (Z.ltb_ge _ _) Ge) in Hms1.
       rewrite (Defl6x_3.extra_loopm_stop _ gzh X (ds_pending X) lft ltac:(lia)).
       exists R1, M1, m1a. cbn [DGzA_T.exA_res_pc DGzA_T.exA_res_st DGzA_T.exA_res_post].
       split; [exact Hms1|]. split; [exact Hag1|]. split; [exact HDI1|]. split; [exact HAF1|]. split; [exact HFR1|].
       split; [| intros r Hr; frx Hfr1; reflexivity].
       split; [exact A27|]. split; [exact A20|]. split; [exact (Afit ltac:(lia))|]. split; [reflexivity|].
       split; [exact HSI|]. split; [exact EG|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
       split; [kreg|]. split; [kreg|]. split; [kreg|]. split; [kreg|]. split; [kreg|].
       split; [exact HX01 | exact H1441]. }
  rewrite (proj2 (Z.ltb_lt _ _) Lt) in Hms1.
  destruct (Atr Lt) as (B1 & B10 & B11 & B12 & HX11).
  (* the first trip *)
  destruct (t1_run R1 m1a M1 X regs0 l lft HDI1 HAF1 HFR1 H1441 HX01 HX11 B1 B10 B11 B12 ltac:(kreg) ltac:(kreg)
              ltac:(kreg) A9 ltac:(kreg) ltac:(kreg) A20 ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg)
              EG EX HSI ltac:(lia) ltac:(lia) Lt)
    as (R2 & M2 & m1b & Hms2 & Hag2 & HDI2 & HAF2 & HFR2 & H1442 & HX02 & HX12 & HX22 & H40 & Hfr2).
  rewrite Defl6x_3.extra_loopm_S, (proj2 (Z.ltb_lt _ _) Lt),
    (Defl6x_3.wrap32_small (ds_pending_buf_size X - ds_pending X)),
    (Defl6x_3.wrap32_small (lft - (ds_pending_buf_size X - ds_pending X))) by lia_k.
  cbv beta iota zeta.
  pose proof (trip_factsS X l EX HSI ltac:(lia) ltac:(lia)) as (SIt & Ept & Ebt & EGt & Egt).
  set (t := Defl6x_3.ex_trip gzh X (ds_pending X)) in *.
  pose proof SIt as (HYt & _).
  pose proof (Defl6x_2.fp_counts t HYt ltac:(lia_k)) as (Fp & _).
  pose proof (Defl6x_2.fp_keeps t HYt) as (Kb & _ & Kg & Kz).
  destruct (Z.eqb_spec (ds_pending (flush_pending t)) 0) as [Z0|Z0]; cbn [negb].
  2: { (* output still pending: last_flush := -1 *)
       destruct (exA_retS R2 m1b M2 (flush_pending t) regs0 HDI2 HAF2 HFR2 ltac:(kreg) Z0 ltac:(lia_k))
         as (R3 & Hms3 & E12 & Hfr3).
       exists R3, M2, m1b. cbn [DGzA_T.exA_res_pc DGzA_T.exA_res_st DGzA_T.exA_res_post].
       split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
       split; [eapply agree_out_trans; [exact Hag1 | exact Hag2]|]. split; [exact HDI2|].
       split; [exact HAF2|]. split; [exact HFR2|]. split; [exact E12|].
       intros r Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity. }
  pose proof (Defl6x_2.SI_flush0 ds t (ds_pending X) SIt ltac:(lia_k) Z0) as SIx.
  (* pending = 0: the loop's re-entry *)
  destruct (exA_re0S R2 m1b M2 (flush_pending t) regs0 HDI2 HAF2 HFR2 ltac:(kreg) Z0)
    as (R3 & Hms3 & C11 & Hfr3).
  destruct (l0_blkS R3 m1b M2 (flush_pending t) regs0 lft (ds_pending_buf_size X - ds_pending X) HDI2 HAF2 HFR2 H1442
              HX02 HX12 HX22 H40 ltac:(kreg) ltac:(kreg) C11 ltac:(kreg) Z0 ltac:(rewrite Kb, Ebt; lia_k) ltac:(lia_k)
              ltac:(lia_k))
    as (R4 & M4 & m1c & Hms4 & Hag4 & HDI4 & HAF4 & HFR4 & H1444 & HX04 & HX24 & D27 & D25 & D11 & D22 & D19 & D24
        & D26 & Dlp & Dex & Hfr4).
  unfold DGzA_J.l0_pc in Hms4. rewrite Kb, Ebt in Hms4, Dlp, Dex.
  destruct (Z_lt_le_dec (ds_pending_buf_size X) (lft - (ds_pending_buf_size X - ds_pending X))) as [Lt2|Ge2].
  - (* the loop *)
    rewrite (proj2 (Z.ltb_lt _ _) Lt2) in Hms4.
    destruct (Dlp Lt2) as (HXL4 & D12).
    destruct (loop_runS (Datatypes.S (Z.to_nat lft)) R4 m1c M4 (flush_pending t) regs0 l
                (lft - (ds_pending_buf_size X - ds_pending X))
                HDI4 HAF4 HFR4 H1444 HX04 HX24 HXL4 ltac:(kreg) ltac:(kreg) D19 D11 ltac:(rewrite Kb, Ebt; exact D12)
                D22 D25 ltac:(kreg) ltac:(kreg) D24 D26 D27 ltac:(rewrite Kg, EGt; exact EG) EX SIx Z0
                ltac:(rewrite Kz, Egt; lia_k) ltac:(rewrite Kz, Egt; lia_k) ltac:(rewrite Kb, Ebt; lia_k) ltac:(lia_k))
      as (R5 & M5 & m1d & Hms5 & Hag5 & HDI5 & HAF5 & HFR5 & Hpost & Hfr5).
    exists R5, M5, m1d.
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|];
            eapply mstepsF_trans; [exact Hms3|]; eapply mstepsF_trans; [exact Hms4 | exact Hms5]|].
    split; [eapply agree_out_trans; [exact Hag1|]; eapply agree_out_trans; [exact Hag2|];
            eapply agree_out_trans; [exact Hag4 | exact Hag5]|].
    split; [exact HDI5|]. split; [exact HAF5|]. split; [exact HFR5|]. split; [exact Hpost|].
    intros r Hr. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - (* room for the rest: the final copy *)
    rewrite (proj2 (Z.ltb_ge _ _) Ge2) in Hms4.
    rewrite (Defl6x_3.extra_loopm_stop _ gzh (flush_pending t) 0 (lft - (ds_pending_buf_size X - ds_pending X))
               ltac:(rewrite Z0, Kb, Ebt; lia)).
    destruct (Dex Ge2) as (_ & D20).
    exists R4, M4, m1c. cbn [DGzA_T.exA_res_pc DGzA_T.exA_res_st DGzA_T.exA_res_post].
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|];
            eapply mstepsF_trans; [exact Hms3 | exact Hms4]|].
    split; [eapply agree_out_trans; [exact Hag1|]; eapply agree_out_trans; [exact Hag2 | exact Hag4]|].
    split; [exact HDI4|]. split; [exact HAF4|]. split; [exact HFR4|].
    split; [| intros r Hr; frx Hfr4; frx Hfr3; frx Hfr2; frx Hfr1; reflexivity].
    split; [exact D27|]. split; [exact D20|]. split; [exact D11|]. split; [exact Z0|]. split; [exact SIx|].
    split; [rewrite Kg, EGt; exact EG|]. split; [rewrite Kz, Egt; lia_k|]. split; [rewrite Kz, Egt; lia_k|].
    split; [rewrite Z0; lia_k|]. split; [lia_k|].
    split; [exact D19|]. split; [exact D22|]. split; [exact D25|]. split; [exact D24|]. split; [exact D26|].
    split; [exact HX04 | exact H1444].
Qed.

(** * The model's final copy (Defl6x_3.ex_fin at beg = pending): the pending buffer's facts, the record, gzindex 0 *)
Lemma fin_facts : forall Y l lft, gzh_extra gzh = Some l -> Defl6x_2.SI ds Y (ds_pending Y) -> 0 <= ds_gzindex Y ->
  ds_gzindex Y + lft <= Z.land (gzh_extra_len gzh) 65535 -> 0 <= lft -> ds_pending Y + lft <= ds_lit_bufsize ds * 4 ->
  Defl6x_2.SI ds (Defl6x_3.ex_fin gzh Y (ds_pending Y) lft) (ds_pending (Defl6x_3.ex_fin gzh Y (ds_pending Y) lft))
  /\ ds_gzhead (Defl6x_3.ex_fin gzh Y (ds_pending Y) lft) = ds_gzhead Y
  /\ ds_gzindex (Defl6x_3.ex_fin gzh Y (ds_pending Y) lft) = 0.
Proof.
  intros Y l lft EX HSI Hg0 Hg1 Hl0 Hpl.
  pose proof HGX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & _).
  rewrite EX in Bx. destruct Bx as (_ & _ & _ & Bs).
  pose proof (Defl6x_3.SI_cx ds gzh l Y (ds_pending Y) lft EX HSI Bs Hg0 Hg1 Hl0 Hpl) as SIx.
  pose proof SIx as (_ & _ & _ & _ & _ & Hbyx & _).
  pose proof HSI as (_ & Hb & _).
  assert (Ep : ds_pending (copy_extra gzh Y lft) = ds_pending Y) by (unfold copy_extra; dsred; reflexivity).
  assert (Eh : ds_gzhead (copy_extra gzh Y lft) = ds_gzhead Y) by (unfold copy_extra; dsred; reflexivity).
  unfold Defl6x_3.ex_fin. cbv zeta. rewrite Ep.
  unfold hcrc_update.
  match goal with |- context [if ?b then _ else _] => destruct b end.
  - assert (SIc : Defl6x_2.SI ds (crc_pending (set_pending (copy_extra gzh Y lft) (ds_pending Y + lft)) (ds_pending Y))
                    (ds_pending Y)).
    { unfold crc_pending. apply Defl6x_2.SI_adler; [exact SIx|].
      match goal with |- 0 <= ?v < _ => assert (Rv : 0 <= v < 2 ^ 32) end.
      { apply crc32_upd_range. intros b Hb'. eapply arr_slice_In; [| exact Hb']. intros i Hi. apply Hbyx. lia. }
      lia. }
    split; [eapply Defl6x_2.SI_sg; exact SIc|].
    unfold crc_pending. dss. split; [exact Eh | reflexivity].
  - split; [eapply Defl6x_2.SI_sg; exact SIx|].
    dss. split; [exact Eh | reflexivity].
Qed.

(* DeflStgA r2's item (f): the stage post's agree list and keep, from an agree over deflate()'s frame alone *)
Lemma agk_frameA : forall m1 m1', agree_out [(SP, DEFL_FR6a)] m1 m1' ->
  agree_out ((SP, DEFL_FR6a) :: FrameA.fake_out L) m1 m1' /\ FrameA.fk_keep_out [(SP, DEFL_FR6a)] LB m1 m1'.
Proof.
  intros m1 m1' H. split; [| exact (KeepA6a.keep_of_agreeA _ _ _ _ H)].
  eapply agree_out_weaken; [exact H | intros x Hx; cbn [in_franges] in Hx |- *; tauto].
Qed.

(** * D_EXB, EXTRA_STATE's body (+0x10f4): no extra field -> NAME; else the copy (DGzA_T's loop) and the final copy
    (DGzA_S.fin_run) -> NAME, or, output still pending after a flush, last_flush := -1 and Z_OK. zlib 1.4: +0x1104;
    the final copy is DGzA_S.fin_runL (+0x14d8); D_EXB's registers are dreg_of D_EXB at 1.4 *)
Theorem ex_stgA : STMT D_EXB (fun X => ds_status X = EXTRA_STATE /\ P_EXA gzh ds X) (stg_ex gzh) (fun _ => D_NAME)
  (Q_HDRA ds).
Proof.
  intros regs regs0 m1 m X HDI HAFD HREG (E69 & HP).
  pose proof HP as (HSI & Hok & EG). rewrite HGd in EG.
  pose proof (wf_lbs _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH)) as Wlbs.
  assert (HPL : ds_lit_bufsize ds * 4 < 2 ^ 31) by lia.
  pose proof (DGzA_9.land65535A (gzh_extra_len gzh)) as LXL.
  pose proof (Z.mod_pos_bound (gzh_extra_len gzh) (2 ^ 16) ltac:(lia)) as LXB.
  pose proof HAFD as (HAF & HFRM & HSPL & (H176f & H144f) & HHP).
  pose proof (H176f eq_refl) as H176. pose proof (H144f eq_refl) as H144.
  unfold dregA in HREG.
  assert (HFR3 : FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m) by (split; [exact HFRM | split; assumption]).
  assert (P2 : getr regs 2 = zw SP) by (apply HREG; cbn [dreg_of app In]; tauto).
  assert (P18 : getr regs 18 = zw 2147450880) by (apply HREG; cbn [dreg_of app In]; tauto).
  assert (P27 : getr regs 27 = zw S) by (apply HREG; cbn [dreg_of app In]; tauto).
  assert (P19 : getr regs 19 = zw (S + 56)) by (apply HREG; cbn [dreg_of app In]; tauto).
  assert (P25 : getr regs 25 = zw (S + 40)) by (apply HREG; cbn [dreg_of app In]; tauto).
  assert (P22 : getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880)) by (apply HREG; cbn [dreg_of app In]; tauto).
  assert (P8 : getr regs 8 = zw ((p_strm p + 56) / 2 ^ 3 + 2147450880)) by (apply HREG; cbn [dreg_of app In]; tauto).
  assert (P23 : getr regs 23 = zw (p_strm p + 56)) by (apply HREG; cbn [dreg_of app In]; tauto).
  assert (P24 : getr regs 24 = zw (p_strm p + 24)) by (apply HREG; cbn [dreg_of app In]; tauto).
  assert (P26 : getr regs 26 = zw (p_strm p + 32)) by (apply HREG; cbn [dreg_of app In]; tauto).
  unfold Defl6x_T0.hext_okx in Hok.
  unfold stg_ex. rewrite (Defl6x_3.gzx_extra_eq gzh X E69). unfold Defl6x_3.gzx_extra.
  (* the record's Section facts depend on gzh_extra gzh: case on a copy of it *)
  case_eq (gzh_extra gzh); [intros l EX | intros EX].
  2: { (* no extra field: straight to NAME *)
       destruct (exA_noneS regs m1 m X regs0 HDI HAF HFR3 H144 P2 P18 P27 P19 EG EX)
         as (R1 & M1 & m1a & Hms1 & Hag1 & HDI1 & HAF1 & HFR1 & H1441 & Hfr1).
       cbn [fst snd]. exists R1, M1, m1a.
       split; [exact Hms1|]. split; [exact (proj1 (agk_frameA _ _ Hag1))|].
       split; [exact (proj2 (agk_frameA _ _ Hag1))|]. split; [exact HDI1|].
       split; [chase; reflexivity|]. split; [chase; reflexivity|].
       split; [|split].
       + split; [exact HAF1|]. split; [exact (proj1 HFR1)|]. split; [exact (proj1 (proj2 HFR1))|].
         split; [split; [intros _; exact (proj2 (proj2 HFR1)) | intros _; exact H1441]|].
         eapply DI_heapD; [exact HKM | exact HDI1].
       + intros r v Hin. cbn [dreg_of app In] in Hin.
         repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; kregH HREG |]).
         destruct Hin.
       + split; [exact (Defl6x_2.SI_s ds X (ds_pending X) NAME_STATE HSI)|].
         split; [reflexivity|]. try rewrite EX in Hok. exact Hok. }
  try rewrite EX in Hok. cbv beta iota in Hok.
  cbv zeta. rewrite (Defl6x_3.wrap32_small (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex X)) by lia.
  destruct (ex_preA regs m1 m X regs0 l HDI HAF HFR3 H144 P2 P18 P27 P19 P25 P22 P8 P23 P24 P26 EG EX HSI Hok)
    as (R1 & M1 & m1a & Hms1 & Hag1 & HDI1 & HAF1 & HFR1 & Hpost & Hfr1).
  destruct (Defl6x_3.extra_loopm _ gzh X (ds_pending X) _) as [[[s1 beg1] lft1]|x] eqn:Er.
  - (* the final copy, then NAME *)
    cbn [DGzA_T.exA_res_pc DGzA_T.exA_res_st DGzA_T.exA_res_post] in Hms1, HDI1, Hpost.
    destruct Hpost as (B27 & B20 & B11 & Ep & SI1 & EG1 & Hg1 & Hgl & Hpl & Hl0 & B19 & B22 & B25 & B24 & B26 & HX01
                       & H1441).
    subst beg1.
    destruct (fin_runLS R1 m1a M1 s1 regs0 l lft1 HDI1 HAF1 HFR1 H1441 HX01 ltac:(kreg) ltac:(kreg) B19 B11 B20 B27 B22
                B25 EG1 EX SI1 Hg1 Hgl Hl0 Hpl HPL)
      as (R2 & M2 & m1b & Hms2 & Hag2 & HDI2 & HAF2 & HFR2 & H1442 & D13 & D27 & D22 & D19 & Hfr2).
    pose proof (fin_facts s1 l lft1 EX SI1 Hg1 ltac:(lia) Hl0 Hpl) as (SIf & EGf & EIf).
    cbn [fst snd]. exists R2, M2, m1b.
    split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact (proj1 (agk_frameA _ _ (agree_out_trans _ _ _ _ Hag1 Hag2)))|].
    split; [exact (proj2 (agk_frameA _ _ (agree_out_trans _ _ _ _ Hag1 Hag2)))|]. split; [exact HDI2|].
    split; [chase; reflexivity|]. split; [chase; reflexivity|].
    split; [|split].
    + split; [exact HAF2|]. split; [exact (proj1 HFR2)|]. split; [exact (proj1 (proj2 HFR2))|].
      split; [split; [intros _; exact (proj2 (proj2 HFR2)) | intros _; exact H1442]|].
      eapply DI_heapD; [exact HKM | exact HDI2].
    + intros r v Hin. cbn [dreg_of app In] in Hin.
      repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; kregH HREG |]).
      destruct Hin.
    + split; [exact SIf|]. split; [exact (eq_trans EGf (eq_trans EG1 (eq_sym EG)))|]. exact EIf.
  - (* output still pending after a flush: last_flush := -1, Z_OK *)
    cbn [DGzA_T.exA_res_pc DGzA_T.exA_res_st DGzA_T.exA_res_post] in Hms1, HDI1, Hpost.
    destruct (exA_retES R1 m1a M1 x regs0 HDI1 HAF1 HFR1 ltac:(kreg) Hpost)
      as (R2 & M2 & Hms2 & HDI2 & HAF2 & HFR2 & E10 & E2 & Hfr2).
    cbn [fst snd]. exists R2, M2, m1a.
    split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact (proj1 (agk_frameA _ _ Hag1))|].
    split; [exact (proj2 (agk_frameA _ _ Hag1))|]. split; [exact HDI2|].
    split; [chase; reflexivity|]. split; [chase; reflexivity|].
    split; [exact HAF2|]. split; [exact (proj1 HFR2)|]. split; [eapply DI_heapD; [exact HKM | exact HDI2]|].
    split; [exact E2 | exact E10].
Qed.

End Walk.
End FXG.

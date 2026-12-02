(*                     (claim              ; planner                WRITTEN             ): D17b/DUA/Tr2/D6A/DGzA_T.v,
   the r2 port of         /       D17b/D6A/DGzA_T.v (md5             , replay-free by grep -c) through           's
   relabel_a1 + repath_a1 and my w9_fix pass, then the DGzA family's chain (         's              steps 3-5):
                 's               +               (RETARGET of the DKF image range and the image-shadow range to AddrA
   names / shadow_of; shadow_num before lia in acc_by and the FRis closers),          's                  (PROOF ONLY:
   keep_arith before Z.div_mod_to_equations) and                    (PROOF ONLY: disjunction-free lia first in gzsc /
   kit_side / in_zrf). Every other line is the relabelled 11-15 text.
   SPEED PASS (                 , PROOF ONLY,     ): lia_k (keep_arith first, the original lia as fallback) in the
   SLOW sentences at lines 912, 922, 925, 931, 932, 939, 961, 962 of the published edition (16 lias, each closing its own subgoal). *)
(* reloc14 e4c703a3c40a54d0a4de68444122cbf0 *)
(* unit-d            (ASan deflate() G3a, EXTRA_STATE;           /       ): the copy loop. [ltrip_run] one trip from
   the loop head (+0x236c) to the join after its inline flush_pending (+0x25d0): DGzA_K's set-up, DGzA_B's
   __asan_memcpy, the header crc (DGzA_L, DGzA_B, DGzA_M.l3_blk) or none (DGzA_M.l2_skip0), DGzA_P's flush_pending
   instance; [loop_run] the loop against D6U/Defl6x_3.extra_loopm at beg = 0 (U's Defl6x_3.ex_loop), leaving at the
   final copy (+0x14dc) or at the shared last_flush := -1 (+0x1480), with DGzA_N's tail. [trip_facts] the model's
   trip. On DGzA_1's kit and the EXTRA head (                     ). NEW. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CkNullF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflApiF6a DGzA_R0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DGzA_9 DGzA_B DGzA_J DGzA_K DGzA_L DGzA_M DGzA_N DGzA_P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkStmtF6a DeflFinA FlushPendF6a DeflIfpA FrameHeapA DeflBlkApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkZF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Defl6x_2 Defl6x_3.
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
(*                     the library path written out (CkZF6a is required below; see DGzA_8) *)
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
Hypothesis CRCF : CkStmtF6a.crc32_run6aF.
(* zlib 1.4: HCRC_UPDATE calls crc32_z (            's              ) *)
Hypothesis CRCZF : CkZF6a.crc32_z_run6aF.
(* the loop's inline flush_pending (DGzA_P.ifp_extLA) takes these, as        's stages do *)
Variable CI : list (Z * Z).
Hypothesis HFRAME : FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis HATOP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.ATOP + 4096 + K <= sp.
Hypothesis HLIVE : DeflBlkApiF6a.lz_live LB S p zp ds.

(* the pieces at this Section *)
Local Abbreviation l1_blkS := (DGzA_K.l1_blk ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation call_mcxES :=
  (DGzA_B.call_mcxE ROM mem S p zp ds flush ra sp RNG K L HA HF AMEMCPY HKW G E N C gzh HGX HGA HGS).
Local Abbreviation call_crcBDS := (DGzA_B.call_crcBD ROM mem S p zp ds flush ra sp RNG K HA HF HROMI HKW G CRCZF).
Local Abbreviation l2_crcS := (DGzA_L.l2_crc ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation l2_skip0S :=
  (DGzA_M.l2_skip0 ROM mem S p zp ds flush ra sp RNG K L HA HF HKW G E N C gzh HGX HGA HGS).
Local Abbreviation l3_blkS := (DGzA_M.l3_blk ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation l4_retS := (DGzA_N.l4_ret ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation l4_goS := (DGzA_N.l4_go ROM mem S p zp ds flush ra sp RNG K HA HF HKW G).
Local Abbreviation ifpLS :=
  (DGzA_P.ifp_extLA ROM mem S p zp ds flush ra sp RNG K HA HF TFBITS AMEMCPY AHEAPa L st LB CI HFRAME HATOP HLIVE HKW).
Local Abbreviation frame_DI2S := (frame_DI2D ROM mem S p zp ds flush ra sp K HA).
Local Abbreviation frame144_DI2S := (frame144_DI2D ROM mem S p zp ds flush ra sp K HA).

(* a register back through the runs' kept-register facts, to the fact that set it *)
Local Ltac chase :=
  repeat match goal with
         | H : forall r : reg, reg_in r _ = false -> getr ?A r = getr ?B r |- getr ?A ?c = _ =>
             rewrite (H c eq_refl)
         end.
Local Ltac kreg := chase; assumption.
(* a kept-register fact over a list from a run's narrower one *)
Local Ltac frx Hfr := rewrite (Hfr _ ltac:(eapply reg_in_sub; [| eassumption]; reflexivity)).
(* the model's setters under the fields the loop reads *)
Local Ltac dss :=
  rewrite ?DeflateSetters.pending_set_gzindex, ?DeflateSetters.pending_set_strm, ?DeflateSetters.pending_set_pending,
    ?DeflateSetters.pending_buf_size_set_gzindex, ?DeflateSetters.pending_buf_size_set_strm,
    ?DeflateSetters.pending_buf_size_set_pending, ?DeflateSetters.gzhead_set_gzindex, ?DeflateSetters.gzhead_set_strm,
    ?DeflateSetters.gzhead_set_pending, ?DeflateSetters.gzindex_set_gzindex, ?DeflateSetters.gzindex_set_strm,
    ?DeflateSetters.gzindex_set_pending, ?DeflateSetters.strm_set_gzindex, ?DeflateSetters.strm_set_pending.

(** * A cell of deflate()'s own frame [SP, sp) from one DI memory to another with the same base memory (DGzA_S's
    frame_cellDD) *)
Lemma frame_cellDT : forall m1 m m' X X' a (w : nat) v,
  DI m1 m X -> DI m1 m' X' -> SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs m' a w v.
Proof.
  intros m1 m m' X X' a w v (_ & HR1 & _) (_ & HR2 & _) Ha0 Ha1 Hc.
  pose proof HR1 as (_ & _ & _ & _ & _ & _ & (_ & _ & HAG1 & _ & _) & HC1).
  pose proof HR2 as (_ & _ & _ & _ & _ & _ & (_ & _ & HAG2 & _ & _) & HC2).
  pose proof HC1 as (_ & _ & _ & _ & Eo1 & Hao1 & _). pose proof HC2 as (_ & _ & _ & _ & Eo2 & Hao2 & _).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  unfold HIGHMEM_LO, DEFL_FR6a in *.
  set (F := GDo S p zp ds sp K DEFL_FR6a (ds_strm X) ++ GDo S p zp ds sp K DEFL_FR6a (ds_strm X')).
  assert (Hag : agree_out F m m').
  { intros x Hx. unfold F in Hx.
    pose proof (HAG1 x ltac:(intro H; apply Hx; apply DeflFinA.in_franges_appA; left; exact H)) as E1.
    pose proof (HAG2 x ltac:(intro H; apply Hx; apply DeflFinA.in_franges_appA; right; exact H)) as E2. congruence. }
  eapply cell_agree_out; [exact Hag | | lia | lia | exact Hc].
  intros x Hx Hin. unfold F in Hin. apply DeflFinA.in_franges_appA in Hin.
  destruct Hin as [Hin|Hin];
    [apply (out_GDo _ _ _ _ _ _ _ _ _ _ _ HH (ds_strm X) x Hin ltac:(lia))
    | apply (out_GDo _ _ _ _ _ _ _ _ _ _ _ HH (ds_strm X') x Hin ltac:(lia))]; unfold DEFL_FR6a; lia.
Qed.

(** * EXTRA's spill cells across a callee's run (DI against the same base memory on both sides). zlib 1.4: the loop
    carries EXSP0, EXSP2, EXSPL and SPLD144 (the first trip's copy cell of EXSP1 is reused by the loop) *)
Lemma EXSP_DIDT : forall m1 m m' X X', DI m1 m X -> DI m1 m' X' ->
  EXSP0 m /\ EXSP2 m /\ EXSPL m /\ SPLD144 p sp m -> EXSP0 m' /\ EXSP2 m' /\ EXSPL m' /\ SPLD144 p sp m'.
Proof.
  intros m1 m m' X X' H1 H2 ((Q1 & Q2 & Q3 & Q4) & (Q9 & Q10) & (Q11 & Q12 & Q13 & Q14 & Q15 & Q16) & Q17).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold HIGHMEM_LO, DEFL_FR6a in *.
  unfold DGzA_9.EXSP0, DGzA_9.EXSP2, DGzA_J.EXSPL, SPLD144 in *.
  repeat match goal with |- _ /\ _ => split end;
    (eapply frame_cellDT; [exact H1 | exact H2 | unfold DEFL_FR6a; lia | cbn; unfold DEFL_FR6a; lia | eassumption]).
Qed.

(** * flush_pending's premise from the HI facts (       's DflA6a_S.fp_preA_HI) *)
Lemma fp_preA_HIx : forall X, Defl6x_2.HI X -> 0 <= ds_pending X <= ds_lit_bufsize ds * 4 ->
  ds_lit_bufsize ds * 4 < 2 ^ 31 -> FlushPendF6a.fp_preA ds X.
Proof.
  intros X (B1 & B2 & Po & Av & Tt) Hp HPb. unfold FlushPendF6a.fp_preA. cbv zeta. rewrite (Defl6x_2.tfb_id X B1).
  destruct (FlushPendF6a.fp_len_equa X ltac:(lia) ltac:(lia)) as (_ & F1 & _).
  unfold BINV. repeat split; lia.
Qed.

(** * The model's trip (Defl6x_3.ex_trip at beg = pending): the copy fills the buffer, HCRC_UPDATE(beg), gzindex
    += the copy; the pending buffer's facts at it *)
Lemma trip_facts : forall Y l, gzh_extra gzh = Some l -> Defl6x_2.SI ds Y (ds_pending Y) -> 0 <= ds_gzindex Y ->
  ds_gzindex Y + (ds_pending_buf_size Y - ds_pending Y) <= Z.land (gzh_extra_len gzh) 65535 ->
  Defl6x_2.SI ds (Defl6x_3.ex_trip gzh Y (ds_pending Y)) (ds_pending Y)
  /\ ds_pending (Defl6x_3.ex_trip gzh Y (ds_pending Y)) = ds_pending_buf_size Y
  /\ ds_pending_buf_size (Defl6x_3.ex_trip gzh Y (ds_pending Y)) = ds_pending_buf_size Y
  /\ ds_gzhead (Defl6x_3.ex_trip gzh Y (ds_pending Y)) = ds_gzhead Y
  /\ ds_gzindex (Defl6x_3.ex_trip gzh Y (ds_pending Y)) = ds_gzindex Y + (ds_pending_buf_size Y - ds_pending Y).
Proof.
  intros Y l EX HSI Hg0 Hg1.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (wf_lbs _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH)) as Wlbs.
  pose proof HGX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & _).
  rewrite EX in Bx. destruct Bx as (_ & _ & _ & Bs).
  pose proof (Defl6x_3.SI_cx ds gzh l Y (ds_pending Y) (ds_pending_buf_size Y - ds_pending Y) EX HSI Bs Hg0
                ltac:(lia) ltac:(lia) ltac:(lia)) as SIx.
  rewrite (Defl6x_3.ex_trip_eq gzh Y (ds_pending Y) (ds_pending_buf_size Y - ds_pending Y) eq_refl ltac:(lia)).
  replace (ds_pending Y + (ds_pending_buf_size Y - ds_pending Y)) with (ds_pending_buf_size Y) in SIx |- * by lia.
  assert (K2 : ds_pending_buf_size (copy_extra gzh Y (ds_pending_buf_size Y - ds_pending Y)) = ds_pending_buf_size Y
               /\ ds_gzhead (copy_extra gzh Y (ds_pending_buf_size Y - ds_pending Y)) = ds_gzhead Y)
    by (unfold copy_extra; dsred; split; reflexivity).
  destruct K2 as (K2b & K2h).
  pose proof SIx as (_ & _ & _ & _ & Hadx & Hbyx & _).
  unfold hcrc_update.
  match goal with |- context [if ?b then _ else _] => destruct b end.
  - assert (SIc : Defl6x_2.SI ds (crc_pending (set_pending (copy_extra gzh Y (ds_pending_buf_size Y - ds_pending Y))
                                                 (ds_pending_buf_size Y)) (ds_pending Y)) (ds_pending Y)).
    { unfold crc_pending. apply Defl6x_2.SI_adler; [exact SIx|].
      assert (Rv : 0 <= crc32_upd (cs_adler (ds_strm (set_pending (copy_extra gzh Y (ds_pending_buf_size Y - ds_pending Y))
                                                         (ds_pending_buf_size Y))))
                         (arr_slice (ds_pending_buf (set_pending (copy_extra gzh Y (ds_pending_buf_size Y - ds_pending Y))
                                                       (ds_pending_buf_size Y)))
                            (ds_pending Y)
                            (ds_pending (set_pending (copy_extra gzh Y (ds_pending_buf_size Y - ds_pending Y))
                                           (ds_pending_buf_size Y)) - ds_pending Y)) < 2 ^ 32).
      { apply crc32_upd_range. intros b Hb'. eapply arr_slice_In; [| exact Hb']. intros i Hi. apply Hbyx. lia. }
      lia. }
    split; [apply Defl6x_3.SI_gz; exact SIc|].
    unfold crc_pending. dss. rewrite ?K2b, ?K2h. repeat split; reflexivity.
  - split; [apply Defl6x_3.SI_gz; exact SIx|].
    dss. rewrite ?K2b, ?K2h. repeat split; reflexivity.
Qed.

(* zlib 1.4: one trip keeps s11 (left); the loop as a whole changes it (l4_go: left -= copy) *)
Definition TRIP_CLOB : list reg :=
  [1; 5; 6; 7; 9; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 21; 22; 25; 26; 28; 29; 30; 31]%bv.
Definition EXL_CLOB : list reg :=
  [1; 5; 6; 7; 9; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 21; 22; 25; 26; 27; 28; 29; 30; 31]%bv.

(** * One trip of the copy loop, from its head (+0x236c, pending = 0, left > pending_buf_size) to the join after its
    inline flush_pending (+0x25d0): __asan_memcpy of a whole buffer (DGzA_K's set-up, DGzA_B's call), crc32 over it
    when there is a header crc (DGzA_L, DGzA_B, DGzA_M.l3_blk) or not (DGzA_M.l2_skip0), gzindex += it, the inline
    flush_pending (DGzA_P.ifp_extLA). zlib 1.4 (                  ): head +0x2350, join +0x259c; the copy stays in
    s1 and left in s11 (kept); the call is crc32_z; nothing of the loop's is stored in the frame *)
Lemma ltrip_run : forall regs m1 m Y (regs0 : bvmap 5 word) l lft,
  DI m1 m Y -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m -> SPLD144 p sp m ->
  EXSP0 m -> EXSP2 m -> EXSPL m ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 19 = zw (S + 56) -> getr regs 11 = zw 0 ->
  getr regs 12 = zw (ds_pending_buf_size Y) -> getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) ->
  getr regs 25 = zw (S + 40) -> getr regs 8 = zw ((p_strm p + 56) / 2 ^ 3 + 2147450880) ->
  getr regs 23 = zw (p_strm p + 56) -> getr regs 24 = zw (p_strm p + 24) -> getr regs 26 = zw (p_strm p + 32) ->
  ds_gzhead Y = G -> gzh_extra gzh = Some l -> Defl6x_2.SI ds Y 0 -> ds_pending Y = 0 ->
  0 <= ds_gzindex Y -> ds_gzindex Y + lft = Z.land (gzh_extra_len gzh) 65535 -> ds_pending_buf_size Y < lft ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x2350)) : word) m s6a_rom)
      (mkst R ((waddr! (AddrA.f_deflate + 0x259c)) : word) M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] m1 m1'
    /\ DI m1' M (flush_pending (Defl6x_3.ex_trip gzh Y 0)) /\ AF M
    /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M) /\ SPLD144 p sp M
    /\ EXSP0 M /\ EXSP2 M /\ EXSPL M
    /\ getr R 9 = zw (ds_pending_buf_size Y)
    /\ (forall r : reg, reg_in r TRIP_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y regs0 l lft HDI HAF HFR3 H144 HX0 HX2 HXL P2 P18 P19 P11 P12 P22 P25 P8 P23 P24 P26
    EG EX HSI Hp0 Hg0 Hgl Hlt.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (wf_lbs _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH)) as Wlbs.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (DGzA_9.land65535A (gzh_extra_len gzh)) as LXL.
  pose proof (Z.mod_pos_bound (gzh_extra_len gzh) (2 ^ 16) ltac:(lia)) as LXB.
  pose proof HGX as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bx & _).
  rewrite EX in Bx. destruct Bx as (_ & _ & _ & Bs).
  (* the copy's set-up *)
  destruct (l1_blkS regs m1 m Y regs0 HDI HAF HFR3 HX0 HXL P2 P18 P19 P11 P12 EG Hp0 ltac:(lia) ltac:(lia))
    as (R1 & Hms1 & A1 & A10 & A11 & A12 & A9 & Hfr1).
  rewrite Z.sub_0_r in A12, A9.
  (* __asan_memcpy(pending_buf, extra + gzindex, pending_buf_size) *)
  destruct (call_mcxES R1 m1 m Y l (Z.to_nat (ds_pending_buf_size Y)) ((waddr! (AddrA.f_deflate + 0x23c4)) : word)
              HDI HAF ltac:(apply ret_ok_even; reflexivity) EX Hg0 ltac:(lia) ltac:(lia) ltac:(lia) A1
              ltac:(kreg) ltac:(rewrite Hp0; exact A10) A11 ltac:(rewrite Z2Nat.id by lia; exact A12))
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & Hag2 & B2 & Hfr2).
  rewrite Z2Nat.id in HDI2 by lia.
  pose proof (Defl6x_3.SI_cx ds gzh l Y 0 (ds_pending_buf_size Y) EX HSI Bs Hg0 ltac:(lia) ltac:(lia) ltac:(lia)) as SIx.
  rewrite Hp0, Z.add_0_l in SIx.
  pose proof (frame_DI2S m1 m M2 Y _ regs0 HDI HDI2 HFR3) as HFR2.
  destruct (EXSP_DIDT m1 m M2 Y _ HDI HDI2 (conj HX0 (conj HX2 (conj HXL H144)))) as (HX02 & HX22 & HXL2 & H1442).
  set (Y2 := copy_extra gzh Y (ds_pending_buf_size Y)) in *.
  assert (K2 : ds_pending_buf_size Y2 = ds_pending_buf_size Y /\ ds_gzindex Y2 = ds_gzindex Y /\ ds_gzhead Y2 = G
               /\ ds_strm Y2 = ds_strm Y /\ ds_pending Y2 = 0)
    by (subst Y2; unfold copy_extra; dsred; repeat split; assumption || reflexivity).
  destruct K2 as (K2b & K2g & K2h & K2s & K2p).
  rewrite <- K2b in SIx.
  set (Y3 := set_pending Y2 (ds_pending_buf_size Y2)) in *.
  pose proof SIx as (HY3 & _ & _ & _ & Had3 & Hby3 & _).
  assert (EP3 : ds_pending Y3 = ds_pending_buf_size Y) by (subst Y3; dss; exact K2b).
  assert (EG3 : ds_gzindex Y3 = ds_gzindex Y) by (subst Y3; dss; exact K2g).
  destruct (Z.eq_dec (gzh_hcrc gzh) 0) as [H0|H0].
  - (* no header crc: gzindex += the copy *)
    destruct (l2_skip0S R2 m1 M2 Y2 regs0 (ds_pending_buf_size Y) HDI2 HAF2 HFR2 H1442 HX02 HX22 HXL2 B2
                ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg)
                K2h ltac:(rewrite K2b; lia) ltac:(rewrite K2g; lia) ltac:(lia) H0)
      as (R3 & M3 & m1a & Hms3 & Hag3 & HDI3 & HAF3 & HFR33 & H1443 & HX03 & HX23 & HXL3 & Hfr3).
    assert (ET : Defl6x_3.ex_trip gzh Y 0
                 = set_gzindex (set_pending Y2 (ds_pending_buf_size Y2)) (ds_gzindex Y2 + ds_pending_buf_size Y)).
    { unfold Defl6x_3.ex_trip. cbv zeta.
      rewrite Hp0, Z.sub_0_r, (Defl6x_3.wrap32_small (ds_pending_buf_size Y)) by lia.
      unfold hcrc_update. rewrite H0, Z.eqb_refl. cbn [negb andb]. rewrite DeflateSetters.gzindex_set_pending.
      reflexivity. }
    rewrite <- ET in HDI3.
    assert (HHP3 : AHEAPa L RNG st LB M3) by (eapply DI_heapD; [exact HKM | exact HDI3]).
    assert (HFP : FlushPendF6a.fp_preA ds (Defl6x_3.ex_trip gzh Y 0)).
    { rewrite ET. apply fp_preA_HIx; [apply Defl6x_2.HI_gzindex; exact HY3 | dss; lia | lia]. }
    assert (LP : DGzA_P.LPRE S p sp R3 M3).
    { unfold DGzA_P.LPRE.
      split; [kreg|]. split; [kreg|]. split; [kreg|]. split; [kreg|].
      split; [exact (proj2 (proj2 HFR33))|].
      split; [exact HX03|]. split; [exact HX23|]. split; [exact HXL3 | exact H1443]. }
    destruct (ifpLS R3 regs0 m1a M3 (Defl6x_3.ex_trip gzh Y 0) HDI3 HAF3
                (proj1 HFR33) (proj1 (proj2 HFR33)) HHP3 ltac:(kreg) LP HFP)
      as (R6 & M6 & m1c & Hms6 & Hag6 & HDI6 & HAF6 & HFRM6 & HSPL6 & _ & Hfr6 & (O176 & OX0 & OX2 & OXL & O144)).
    exists R6, M6, m1c.
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|];
            eapply mstepsF_trans; [exact Hms3 | exact Hms6]|].
    split; [eapply agree_out_trans; [exact Hag3|];
            eapply agree_out_weaken; [exact Hag6 | intros x Hx; cbn [in_franges] in *; tauto]|].
    split; [exact HDI6|]. split; [exact HAF6|]. split; [exact (conj HFRM6 (conj HSPL6 O176))|].
    split; [exact O144|].
    split; [exact OX0|]. split; [exact OX2|]. split; [exact OXL|].
    split; [kreg|].
    intros r Hr. frx Hfr6. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - (* a header crc: crc32_z over the buffer, adler := it, gzindex += the copy *)
    destruct (l2_crcS R2 m1 M2 Y2 regs0 HDI2 HAF2 HFR2 H1442 HX02 HX22 HXL2 B2
                ltac:(kreg) ltac:(kreg) ltac:(kreg) ltac:(kreg)
                K2h ltac:(rewrite K2b; lia) ltac:(rewrite K2s; exact Had) H0)
      as (R3 & M3 & m1a & Hms3 & Hag3 & HDI3 & HAF3 & HFR33 & H1443 & HX03 & HX23 & HXL3 & C1 & C10 & C11 & C12 & C19
          & Hfr3).
    destruct (call_crcBDS R3 m1a M3 Y3 0 ((waddr! (AddrA.f_deflate + 0x2444)) : word) HDI3 HAF3
                ltac:(apply ret_ok_even; reflexivity) C1 ltac:(kreg)
                ltac:(subst Y3; dss; exact C10) ltac:(rewrite Z.add_0_r; exact C11)
                ltac:(rewrite EP3, Z.sub_0_r, <- K2b; exact C12)
                ltac:(rewrite EP3; lia) ltac:(rewrite EP3; lia) Had3 ltac:(intros i Hi; apply Hby3; lia))
      as (R4 & M4 & Hms4 & HDI4 & HAF4 & Hag4 & D10 & D2 & Hfr4).
    pose proof (frame_DI2S m1a M3 M4 Y3 Y3 regs0 HDI3 HDI4 HFR33) as HFR4.
    destruct (EXSP_DIDT m1a M3 M4 Y3 Y3 HDI3 HDI4 (conj HX03 (conj HX23 (conj HXL3 H1443))))
      as (HX04 & HX24 & HXL4 & H1444).
    set (v := crc32_upd (cs_adler (ds_strm Y3)) (arr_slice (ds_pending_buf Y3) 0 (ds_pending Y3 - 0))) in *.
    assert (Hv : 0 <= v < 2 ^ 64).
    { assert (Rv : 0 <= v < 2 ^ 32).
      { subst v. apply crc32_upd_range. intros b Hb'. eapply arr_slice_In; [| exact Hb']. intros i Hi. apply Hby3. lia. }
      lia. }
    destruct (l3_blkS R4 m1a M4 Y3 regs0 (ds_pending_buf_size Y) v HDI4 HAF4 HFR4 H1444 HX04 HX24 HXL4 D2
                ltac:(kreg) ltac:(kreg) D10 ltac:(kreg) Hv ltac:(rewrite EG3; lia) ltac:(lia))
      as (R5 & M5 & m1b & Hms5 & Hag5 & HDI5 & HAF5 & HFR55 & H1445 & HX05 & HX25 & HXL5 & Hfr5).
    assert (E0P : (0 <? ds_pending Y3) = true) by (apply Z.ltb_lt; lia).
    assert (ET : Defl6x_3.ex_trip gzh Y 0
                 = set_gzindex (set_strm Y3 (cset_adler (ds_strm Y3) v)) (ds_gzindex Y3 + ds_pending_buf_size Y)).
    { unfold Defl6x_3.ex_trip. cbv zeta.
      rewrite Hp0, Z.sub_0_r, (Defl6x_3.wrap32_small (ds_pending_buf_size Y)) by lia.
      change (copy_extra gzh Y (ds_pending_buf_size Y)) with Y2. change (set_pending Y2 (ds_pending_buf_size Y2)) with Y3.
      unfold hcrc_update. rewrite (proj2 (Z.eqb_neq _ _) H0), E0P. cbn [negb andb].
      unfold crc_pending. dss. reflexivity. }
    rewrite <- ET in HDI5.
    assert (HHP5 : AHEAPa L RNG st LB M5) by (eapply DI_heapD; [exact HKM | exact HDI5]).
    assert (HFP : FlushPendF6a.fp_preA ds (Defl6x_3.ex_trip gzh Y 0)).
    { rewrite ET. apply fp_preA_HIx; [apply Defl6x_2.HI_gzindex, Defl6x_2.HI_adler; exact HY3 | dss; lia | lia]. }
    assert (LP : DGzA_P.LPRE S p sp R5 M5).
    { unfold DGzA_P.LPRE.
      split; [kreg|]. split; [kreg|]. split; [kreg|]. split; [kreg|].
      split; [exact (proj2 (proj2 HFR55))|].
      split; [exact HX05|]. split; [exact HX25|]. split; [exact HXL5 | exact H1445]. }
    destruct (ifpLS R5 regs0 m1b M5 (Defl6x_3.ex_trip gzh Y 0) HDI5 HAF5
                (proj1 HFR55) (proj1 (proj2 HFR55)) HHP5 ltac:(kreg) LP HFP)
      as (R6 & M6 & m1c & Hms6 & Hag6 & HDI6 & HAF6 & HFRM6 & HSPL6 & _ & Hfr6 & (O176 & OX0 & OX2 & OXL & O144)).
    exists R6, M6, m1c.
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|];
            eapply mstepsF_trans; [exact Hms3|]; eapply mstepsF_trans; [exact Hms4|];
            eapply mstepsF_trans; [exact Hms5 | exact Hms6]|].
    split; [eapply agree_out_trans; [exact Hag3|]; eapply agree_out_trans; [exact Hag5|];
            eapply agree_out_weaken; [exact Hag6 | intros x Hx; cbn [in_franges] in *; tauto]|].
    split; [exact HDI6|]. split; [exact HAF6|]. split; [exact (conj HFRM6 (conj HSPL6 O176))|].
    split; [exact O144|].
    split; [exact OX0|]. split; [exact OX2|]. split; [exact OXL|].
    split; [kreg|].
    intros r Hr. frx Hfr6. frx Hfr5. frx Hfr4. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
Qed.

(** * Where the copy loop leaves: the final copy (+0x14dc) with s3 = left and s4 = a1 = beg = pending, or, output
    still pending after a flush, the shared last_flush := -1 (+0x1480). zlib 1.4: the final copy from the loop's
    exits at +0x14d8 (s11 = left, s4 = a1 = beg = 0), or the shared +0x147c with a2 = &s->last_flush *)
Definition exA_res_pc (r : (deflate_state * Z * Z) + deflate_state) : word :=
  match r with
  | inl _ => ((waddr! (AddrA.f_deflate + 0x14d8)) : word)
  | inr _ => ((waddr! (AddrA.f_deflate + 0x147c)) : word)
  end.
Definition exA_res_st (r : (deflate_state * Z * Z) + deflate_state) : deflate_state :=
  match r with inl (s, _, _) => s | inr x => x end.
Definition exA_res_post (n : Z) (R : bvmap 5 word) (M : word -> option byte)
    (r : (deflate_state * Z * Z) + deflate_state) : Prop :=
  match r with
  | inl (s1, beg1, lft1) =>
      getr R 27 = zw lft1 /\ getr R 20 = zw beg1 /\ getr R 11 = zw beg1 /\ ds_pending s1 = beg1
      /\ Defl6x_2.SI ds s1 beg1 /\ ds_gzhead s1 = G /\ 0 <= ds_gzindex s1 /\ ds_gzindex s1 + lft1 = n
      /\ ds_pending s1 + lft1 <= ds_lit_bufsize ds * 4 /\ 0 <= lft1
      /\ getr R 19 = zw (S + 56) /\ getr R 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) /\ getr R 25 = zw (S + 40)
      /\ getr R 24 = zw (p_strm p + 24) /\ getr R 26 = zw (p_strm p + 32)
      /\ EXSP0 M /\ SPLD144 p sp M
  | inr _ => getr R 12 = zw (S + 76)
  end.

(** * The copy loop from its head (+0x236c) against Defl6x_3.extra_loopm at beg = 0 (U's Defl6x_3.ex_loop): fuel
    above left. zlib 1.4: from +0x2350 *)
Lemma loop_run : forall n regs m1 m Y (regs0 : bvmap 5 word) l lft,
  DI m1 m Y -> AF m -> FRMSD sp m regs0 /\ SPLD S p flush sp m /\ SPLD176 S sp m -> SPLD144 p sp m ->
  EXSP0 m -> EXSP2 m -> EXSPL m ->
  getr regs 2 = zw SP -> getr regs 18 = zw 2147450880 -> getr regs 19 = zw (S + 56) -> getr regs 11 = zw 0 ->
  getr regs 12 = zw (ds_pending_buf_size Y) -> getr regs 22 = zw ((S + 40) / 2 ^ 3 + 2147450880) ->
  getr regs 25 = zw (S + 40) -> getr regs 8 = zw ((p_strm p + 56) / 2 ^ 3 + 2147450880) ->
  getr regs 23 = zw (p_strm p + 56) -> getr regs 24 = zw (p_strm p + 24) -> getr regs 26 = zw (p_strm p + 32) ->
  getr regs 27 = zw lft ->
  ds_gzhead Y = G -> gzh_extra gzh = Some l -> Defl6x_2.SI ds Y 0 -> ds_pending Y = 0 ->
  0 <= ds_gzindex Y -> ds_gzindex Y + lft = Z.land (gzh_extra_len gzh) 65535 -> ds_pending_buf_size Y < lft ->
  lft < Z.of_nat n ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate + 0x2350)) : word) m s6a_rom)
      (mkst R (exA_res_pc (Defl6x_3.extra_loopm n gzh Y 0 lft)) M s6a_rom)
    /\ agree_out [(SP, DEFL_FR6a)] m1 m1'
    /\ DI m1' M (exA_res_st (Defl6x_3.extra_loopm n gzh Y 0 lft)) /\ AF M
    /\ (FRMSD sp M regs0 /\ SPLD S p flush sp M /\ SPLD176 S sp M)
    /\ exA_res_post (Z.land (gzh_extra_len gzh) 65535) R M (Defl6x_3.extra_loopm n gzh Y 0 lft)
    /\ (forall r : reg, reg_in r EXL_CLOB = false -> getr R r = getr regs r).
Proof.
  induction n as [|n IH]; intros regs m1 m Y regs0 l lft HDI HAF HFR3 H144 HX0 HX2 HXL P2 P18 P19 P11 P12 P22 P25
    P8 P23 P24 P26 P27 EG EX HSI Hp0 Hg0 Hgl Hlt Hfu.
  { pose proof HSI as (_ & _ & _ & Hpbs & _). pose proof (wf_lbs _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH)) as Wlbs. lia. }
  pose proof (wf_lbs _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH)) as Wlbs.
  pose proof HSI as (HY & Hb & Hp & Hpbs & Had & Hby & Hlen).
  pose proof (DGzA_9.land65535A (gzh_extra_len gzh)) as LXL.
  pose proof (Z.mod_pos_bound (gzh_extra_len gzh) (2 ^ 16) ltac:(lia)) as LXB.
  rewrite Defl6x_3.extra_loopm_S, Hp0, (proj2 (Z.ltb_lt (ds_pending_buf_size Y) (0 + lft)) ltac:(lia_k)), Z.sub_0_r,
    (Defl6x_3.wrap32_small (ds_pending_buf_size Y)), (Defl6x_3.wrap32_small (lft - ds_pending_buf_size Y)) by lia_k.
  cbv beta iota zeta.
  destruct (ltrip_run regs m1 m Y regs0 l lft HDI HAF HFR3 H144 HX0 HX2 HXL P2 P18 P19 P11 P12 P22 P25 P8 P23 P24 P26
              EG EX HSI Hp0 Hg0 Hgl Hlt)
    as (R1 & M1 & m1a & Hms1 & Hag1 & HDI1 & HAF1 & HFR1 & H1441 & HX01 & HX21 & HXL1 & Q9 & Hfr1).
  pose proof (trip_facts Y l EX ltac:(rewrite Hp0; exact HSI) Hg0 ltac:(lia)) as TF. rewrite Hp0 in TF.
  destruct TF as (SIt & Ept & Ebt & EGt & Egt). rewrite Z.sub_0_r in Egt.
  set (t := Defl6x_3.ex_trip gzh Y 0) in *.
  pose proof SIt as (HYt & _).
  pose proof (Defl6x_2.fp_counts t HYt ltac:(lia_k)) as (Fp & _).
  pose proof (Defl6x_2.fp_keeps t HYt) as (Kb & _ & Kg & Kz).
  destruct (Z.eqb_spec (ds_pending (flush_pending t)) 0) as [Z0|Z0]; cbn [negb].
  2: { destruct (l4_retS R1 m1a M1 (flush_pending t) regs0 HDI1 HAF1 HFR1 ltac:(kreg) Z0 ltac:(lia_k))
         as (R2 & Hms2 & E12 & Hfr2).
       exists R2, M1, m1a. cbn [exA_res_pc exA_res_st exA_res_post].
       split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|]. split; [exact Hag1|]. split; [exact HDI1|].
       split; [exact HAF1|]. split; [exact HFR1|]. split; [exact E12|].
       intros r Hr. frx Hfr2. frx Hfr1. reflexivity. }
  pose proof (Defl6x_2.SI_flush0 ds t 0 SIt ltac:(lia_k) Z0) as SIx.
  destruct (l4_goS R1 m1a M1 (flush_pending t) regs0 lft (ds_pending_buf_size Y) HDI1 HAF1 HFR1 HX01 HX21
              ltac:(kreg) ltac:(kreg) Q9 Z0 ltac:(rewrite Kb, Ebt; lia_k) ltac:(lia_k) ltac:(lia_k))
    as (R2 & Hms2 & B27 & B25 & B11 & B22 & B19 & B26 & B12 & Bex & Hfr2).
  unfold DGzA_N.l4_pc in Hms2. rewrite Kb, Ebt in Hms2, B12, Bex.
  destruct (Z_lt_le_dec (ds_pending_buf_size Y) (lft - ds_pending_buf_size Y)) as [Lt|Ge].
  - (* another trip *)
    rewrite (proj2 (Z.ltb_lt _ _) Lt) in Hms2.
    destruct (IH R2 m1a M1 (flush_pending t) regs0 l (lft - ds_pending_buf_size Y)
                HDI1 HAF1 HFR1 H1441 HX01 HX21 HXL1 ltac:(kreg) ltac:(kreg) B19 B11
                ltac:(rewrite Kb, Ebt; exact B12) B22 B25 ltac:(kreg) ltac:(kreg) ltac:(kreg) B26 B27
                ltac:(rewrite Kg, EGt; exact EG) EX SIx Z0 ltac:(rewrite Kz, Egt; lia_k) ltac:(rewrite Kz, Egt; lia_k)
                ltac:(rewrite Kb, Ebt; lia_k) ltac:(lia_k))
      as (R3 & M3 & m1c & Hms3 & Hag3 & HDI3 & HAF3 & HFR3' & Hpost & Hfr3).
    exists R3, M3, m1c.
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
    split; [eapply agree_out_trans; [exact Hag1 | exact Hag3]|].
    split; [exact HDI3|]. split; [exact HAF3|]. split; [exact HFR3'|]. split; [exact Hpost|].
    intros r Hr. frx Hfr3. frx Hfr2. frx Hfr1. reflexivity.
  - (* room for the rest: the final copy *)
    rewrite (proj2 (Z.ltb_ge _ _) Ge) in Hms2.
    rewrite (Defl6x_3.extra_loopm_stop n gzh (flush_pending t) 0 (lft - ds_pending_buf_size Y)
               ltac:(rewrite Z0, Kb, Ebt; lia)).
    pose proof (Bex Ge) as B20.
    exists R2, M1, m1a. cbn [exA_res_pc exA_res_st exA_res_post].
    split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact Hag1|].
    split; [exact HDI1|]. split; [exact HAF1|]. split; [exact HFR1|].
    split; [| intros r Hr; frx Hfr2; frx Hfr1; reflexivity].
    split; [exact B27|]. split; [exact B20|]. split; [exact B11|]. split; [exact Z0|]. split; [exact SIx|].
    split; [rewrite Kg, EGt; exact EG|]. split; [rewrite Kz, Egt; lia_k|]. split; [rewrite Kz, Egt; lia_k|].
    split; [rewrite Z0; lia_k|]. split; [lia_k|].
    split; [exact B19|]. split; [exact B22|]. split; [exact B25|].
    split; [kreg|]. split; [exact B26|].
    split; [exact HX01 | exact H1441].
Qed.

End Walk.
End FXG.

(*            (shared C5               , rules                ):                           ,                 11-15 text                        (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 cd34501c9a8cd58985e06a311dbbe421 *)
(* unit-d            (ASan deflate() G2, the GZIP_STATE stage;           /       ): the NULL record (gzhead = 0) after
   the flush_pending call (+0x1088): the pending test, then D_EX (+0x10ec) with the stage registers reloaded from the
   frame, or `last_flush := -1; return Z_OK` through the epilogue; and [gzn_stg], ST_GZN for DeflTopA.dparts_at: D_GZ at
   status 57 with no record, against DeflChainA_M.stg_gz under DeflPreA.P_GZNA, composed from DGzA_1's gz57_pre /
   crc0_call / gzb_blk, DGzA_2's gzn_hdr, FlushPendF6a.call_fpA and the two blocks here. On DGzA_1's kit
   (               ). NEW. *)
(* BOTH image (ASan + UBSan; subagent C of           ,           ): a re-walk of D6A/DGzA_3.v on the both code
   (both-patched.dis, deflate at deflate+0x0, frame 256): the two blocks after the flush_pending call (+0x1424) run to
   D_EX (+0x1480) or to the epilogue (+0x2c08); gzn_stg is composed from the both DGzA_1 / DGzA_2 pieces *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require KeepA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CkNullF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FlushPendF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Defl6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflateHdr4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DGzA_2.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (as          's DGzA editions; proof only) *)
Local Ltac symex_read_hook ::= sh_rd.
(* speed (proof only;          's port of          's DRlA6a_4b edition         ): a shadow byte's address bound, for the
   runs' side goals, and E1.SymEx2Tac.symex_auto word for word with these two shapes tried first *)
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
(* the callees: crc32(0, Z_NULL, 0) (       's, asked       ), flush_pending's (FlushPendF6a); the instance's ROM keeps
   the memory invariant *)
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
(* RETARGET (         , AU): the image range and its shadow by name (DeflKitF6a.DKF's form); the 11-15 literals were the
   11-15 image's *)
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

(*             (    , proof only): keep only the Z-arithmetic facts before a whole-context Z.div_mod_to_equations.
   The 11-15 tactics stay as the fallback of each first [..]. *)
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
(* r2: FRis's bounds are shadow_of terms over AddrAU numerals; computed before lia (11-15 had literals;          's step) *)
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

(* speed (proof only,          's side_fast as           ported it): the shadow-address bound goals first, by the
   lemmas above; side_closer for the rest and as the fallback *)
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
(*     (2) (         's edit, proof only): disjunction-free lia first, every 11-15 branch kept after it *)
Local Ltac lia_nd0 := repeat match goal with H : _ \/ _ |- _ => clear H end; lia.
Local Ltac lia_nd := first [ lia_nd0 | lia ].
(* the region band facts (HIGHMEM_LO literal) are not used by the frame disjointness goals (         ) *)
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

(** * The NULL record's model: deflate_gzip_header as the walk's pieces *)
Lemma gzip_s3_eqA : forall X, RefDeflateHdr4.gzip_s3_spec X = gzn_st (gzb_st X).
Proof using .
  intros X. unfold RefDeflateHdr4.gzip_s3_spec, gzn_st, gzb_st, gz_xflA. cbv zeta.
  rewrite !DeflateSetters.level_put_byte, !DeflateSetters.strategy_put_byte, DeflateSetters.level_set_strm,
    DeflateSetters.strategy_set_strm.
  reflexivity.
Qed.

Lemma stg_gzn_eq : forall gzh X, ds_gzhead X = 0 ->
  stg_gz gzh X = (let s := flush_pending (gzn_st (gzb_st X)) in
                  if negb (ds_pending s =? 0) then (set_last_flush s (-1), Some Z_OK) else (s, None)).
Proof using .
  intros gzh X G0. unfold stg_gz, deflate_gzip_header_g. rewrite G0, Z.eqb_refl.
  rewrite (RefDeflateHdr4.deflate_gzip_header_spec X). rewrite gzip_s3_eqA. reflexivity.
Qed.

Lemma fp_preA_of6 : forall Y, Defl6_M_free.fp_pre6 (ds_lit_bufsize ds * 4) Y -> FlushPendF6a.fp_preA ds Y.
Proof using S p.
  intros Y (HB & H1 & H2 & H3 & H4 & H5 & H6). unfold FlushPendF6a.fp_preA. cbv zeta.
  (* both: FlushPendF6a.fp_len_equa's closed form has two more arguments (a Z and a ds_ptrs of its Section, not in
     its statement): S and p *)
  pose proof (FlushPendF6a.fp_len_equa S p (tr_flush_bits Y) ltac:(lia) ltac:(lia)) as (_ & L1 & L2).
  split; [exact HB|]. repeat split; lia.
Qed.

(** * After flush_pending, pending = 0: the stage registers back from the frame, then D_EX (+0x1424 -> +0x1480).
    BOTH image (deflate+0x1424 .. deflate+0x1480): S + 40 is s0 and its shadow address comes from SP + 136; S + 8 and its shadow
    address are s7 / s8 (kept across the call); D_EX's registers a0 = status, a2 = strm (SP + 144), a1 = flush
    (SP + 120) are loaded; nothing else is reloaded *)
Lemma gzf_ex : forall regs m1 m Y (regs0 : bvmap 5 word),
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 8) / 2 ^ 3 + 2147450880) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y = 0 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status Y < 2 ^ 31 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1424)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1480)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_status Y) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FRf FRs FRsd HH HKW.
  intros regs m1 m Y regs0 HDI HAF (HFRM & HSPL & H176) P2 P8 P23 P24 Hp0 Hst.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof HDI as (HB & HRZ & HS3). pose proof HRZ as (_ & _ & _ & _ & _ & _ & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _).
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40. pose proof (ds6a_status _ _ _ _ Hsc) as C8.
  rewrite Hp0 in C40.
  (* both: SPLD's cells the run reads: SP + 120 = flush (9th), SP + 136 = the shadow address of S + 40 (10th),
     SP + 144 = strm (11th) *)
  pose proof HSPL as (_ & _ & _ & _ & _ & _ & _ & _ & Q120 & Q136 & Q144).
  unfold cell in C40, C8, Q120, Q136, Q144.
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _). unfold ds6_SIZE, zsl_SIZE in SSS, SST.
  pose proof (DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _).
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in A0, A1, A5, A6.
  unfold mapped, ds6_SIZE, dsl_SIZE in MF, MS, MP. unfold HIGHMEM_LO, DEFL_FR6a in *.
  (* both (listing l.100812-l.100835): ten instructions, three branches, every one taken (the shadow of S + 40,
     the pending test, the shadow of S + 8); the seven first reads in order *)
  run_gen ([(2, EVar 33%nat); (8, EAdd (EVar 32%nat) (ELit 40)); (23, EAdd (EVar 32%nat) (ELit 8));
            (24, EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880))]) 40%nat
    [true; true; true]
    [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (ELit 0);
     RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 35%nat); RVal (EVar 34%nat)]
    [(36%nat, 2 ^ 31)] [ds_status Y].
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-GZFE" g; fail end.
  exists R. split; [exact Hms|].
  repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(** * After flush_pending, pending <> 0: last_flush := -1 (BOTH image: S + 76 and its shadow address come from
    SP + 80 / SP + 72; the store is in the shared block at deflate+0x2bf8), a0 := Z_OK, to the epilogue
    (+0x1424 -> +0x2c08) *)
Lemma gzf_ret : forall regs m1 m Y (regs0 : bvmap 5 word),
  DI m1 m Y -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp m regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y <> 0 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_pending Y < 2 ^ 63 ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x1424)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.pc_epiA M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ DI m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_last_flush Y (-1)) /\ AF M /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.FRMSD sp M regs0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD176 S sp M)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 11; 12]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using FRf FRs FRsd HH HKW.
  intros regs m1 m Y regs0 HDI HAF HFR3 P2 P8 Hp0 Hp63.
  pose proof HFR3 as (HFRM & HSPL & H176).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof HDI as (HB & HRZ & HS3). pose proof HRZ as (_ & _ & _ & _ & _ & _ & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _).
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40.
  (* both: SPLD's cells the run reads: SP + 72 = the shadow address of S + 76 (3rd), SP + 80 = S + 76 (4th),
     SP + 136 = the shadow address of S + 40 (10th) *)
  pose proof HSPL as (_ & _ & Q72 & Q80 & _ & _ & _ & _ & _ & Q136 & _).
  unfold cell in C40, Q72, Q80, Q136.
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _). unfold ds6_SIZE, zsl_SIZE in SSS, SST.
  pose proof (DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _).
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in A0, A1, A5, A6.
  unfold mapped, ds6_SIZE, dsl_SIZE in MF, MS, MP. unfold HIGHMEM_LO, DEFL_FR6a in *.
  (* both (listing l.100812-l.100821, l.102337-l.102340): the shadow of S + 40 (taken), the pending test (not
     taken), the shadow of S + 76 (`bnez`: not taken, then `j deflate+0x2bf8`); the six first reads in order *)
  run_gen ([(2, EVar 33%nat); (8, EAdd (EVar 32%nat) (ELit 40))])
    40%nat
    [true; false; false]
    [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 36%nat);
     RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 76)) 3) (ELit 2147450880)); RVal (ELit 0);
     RVal (EAdd (EVar 32%nat) (ELit 76))]
    [(36%nat, 2 ^ 63)] [ds_pending Y].
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-GZFR" g; fail end.
  exists R. eexists. split; [exact Hms|].
  split; [eapply DI_st_last_flushD; first [exact HA | exact HDI | reflexivity]|].
  split; [af_chain; exact HAF|].
  split; [aparts; fr_chain; exact HFR3|].
  split; [reg1 HR Hfr|]. split; [reg1 HR Hfr|]. fr_weak Hfr.
Qed.

(* a register back through the runs' kept-register facts, to the first run's input or to the run that set it *)
Local Ltac chase :=
  repeat match goal with
         | H : forall r : reg, reg_in r _ = false -> getr ?A r = getr ?B r |- getr ?A ?c = _ =>
             rewrite (H c eq_refl)
         end.
(* then the fact of the run that set it, or the stage entry's (HREG) *)
Local Ltac kreg H := chase; first [ assumption | apply H; cbn [dreg_of app In]; tauto ].

(* the earlier files' pieces at this Section *)
(* both: the delivered DGzA_1 / DGzA_2 pieces carry the window premise with flush_pending's ASan frame number (96);
   it follows from this Section's HKW (112):           's        of           *)
Let HKW96 : DEFL_FR6a + 96 + 4096 <= K := ltac:(clear - HKW; lia).
Local Abbreviation gz57_preS := (gz57_pre ROM mem S p zp ds flush ra sp RNG K AHEAPa L st LB HA HF HKW96).
Local Abbreviation crc0_callS := (crc0_call ROM mem S p zp ds flush ra sp RNG K HA HF CRCNF HROMI HKW96).
Local Abbreviation gzb_blkS := (gzb_blk ROM mem S p zp ds flush ra sp RNG K HA HF HKW96).
Local Abbreviation gzn_hdrS := (gzn_hdr ROM mem S p zp ds flush ra sp RNG K HA HF HKW96).
Local Abbreviation frame_DI2S := (frame_DI2D ROM mem S p zp ds flush ra sp K HA).
(* both: flush_pending's non-null next_out (FlushPendF6a's HAL) is the kit's fact zrh_O *)
Local Abbreviation call_fpS := (FlushPendF6a.call_fpA ROM mem S p zp ds flush ra sp K DEFL_FR6a RNG HA HKW TFBITS AMEMCPY HF
                                  (zrh_O _ _ _ _ _ _ _ HL)).

(** * ST_GZN: D_GZ at status 57 with no record, against stg_gz under P_GZNA *)
Lemma gzn_stg : forall gzh,
  STMT D_GZ (fun X => ds_status X = GZIP_STATE /\ ds_gzhead X = 0 /\ P_GZNA ds X) (stg_gz gzh) (fun _ => D_EX)
    (fun _ _ => True).
Proof using AMEMCPY CRCNF FRf FRs FRsd HKM HKW96 HL HROMI TFBITS.
  intros gzh regs regs0 m1 m X HDI HAFD HREG (E57 & G0 & HP).
  pose proof HP as (Hlv & Hsg & Hp0 & HPBL & Hfp & Hpf & Hsf).
  rewrite gzip_s3_eqA in Hfp, Hpf, Hsf.
  pose proof (fp_preA_of6 _ Hfp) as Hfpa.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  (* both: AFD has no SPLD144 part, and at D_GZ no SPLD176 yet (dhdr D_GZ = false): gz57_pre writes its cell *)
  pose proof HAFD as (HAF & HFRM & HSPL & _ & HHP).
  unfold HIGHMEM_LO, DEFL_FR6a in HHI, HFK, HKF.
  (* the GZIP test and the call's set-up; both: ONE frame store, SP + 128 := S + 56 (SPLD176's cell), on both
     memories *)
  destruct (gz57_preS regs regs0 m1 m X HDI HAFD HREG E57) as (R1 & Hms1 & A1 & A2 & A11 & A18 & A14 & Hfr1).
  set (bs := Z_to_le_bytes 8 (S + 56)) in Hms1.
  assert (Lbs : Z.of_nat (length bs) = 8) by (unfold bs; rewrite length_Z_to_le_bytes; reflexivity).
  set (ma := wbytes m (zw (SP + 128)) bs) in Hms1.
  set (m1a := wbytes m1 (zw (SP + 128)) bs).
  assert (HDIa : DI m1a ma X) by (eapply DI_st_topD; [eassumption | exact HDI | unfold DEFL_FR6a; lia | lia]).
  assert (HAFa : AF ma) by (eapply AF_wbytes_topD; [eassumption | exact HAF | unfold DEFL_FR6a; lia | lia]).
  assert (HFRa : FRMSD sp ma regs0 /\ SPLD S p flush sp ma /\ SPLD176 S sp ma).
  { assert (HB0 : 0 <= sp - 256) by lia. assert (HB1 : sp - 256 + 256 <= 2 ^ 64) by lia.
    split; [unfold FRMSD in *; unfold DEFL_FR6a in *; repeat split; frame_cells; apply HFRM|].
    split; [unfold SPLD in *; unfold DEFL_FR6a in *; repeat split; frame_cells; apply HSPL|].
    unfold SPLD176, DEFL_FR6a. apply cell_write_same; [lia | lia]. }
  (* crc32(0, Z_NULL, 0) *)
  destruct (crc0_callS R1 m1a ma X ((waddr! (AddrAU.f_deflate + 0x748)) : word) HDIa HAFa
              ltac:(rewrite A1; apply bv_eq; vm_compute; reflexivity) ltac:(apply ret_ok_even; reflexivity) A2 A11)
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & _ & B10 & B2 & Hfr2).
  pose proof (frame_DI2S m1a ma M2 X X regs0 HDIa HDI2 HFRa) as HFR2.
  (* adler := 0, 31 / 139 / 8, the gzhead load; both: registers sp, s5, s3 = S, s2 = strm (gz57_pre's), a0 = 0
     (crc32's), s0 = S + 40 *)
  destruct (gzb_blkS R2 m1a M2 X regs0 HDI2 HAF2 (proj1 HFR2) (proj1 (proj2 HFR2)) (proj2 (proj2 HFR2)) B2
              ltac:(kreg HREG) ltac:(kreg HREG)
              ltac:(kreg HREG) B10 ltac:(kreg HREG)
              ltac:(lia) ltac:(lia) ltac:(rewrite G0; lia))
    as (R3 & M3 & Hms3 & HDI3 & HAF3 & HFR3 & C11 & C10 & C12 & C15 & C16 & C18 & C25 & Hfr3).
  rewrite G0 in C11.
  (* the NULL record's bytes and status 113 *)
  assert (Gp : ds_pending (gzb_st X) = 3)
    by (unfold gzb_st; rewrite !DeflateSetters.pending_put_byte, DeflateSetters.pending_set_strm; lia).
  assert (Gl : ds_level (gzb_st X) = ds_level X)
    by (unfold gzb_st; rewrite !DeflateSetters.level_put_byte, DeflateSetters.level_set_strm; reflexivity).
  assert (Gs : ds_strategy (gzb_st X) = ds_strategy X)
    by (unfold gzb_st; rewrite !DeflateSetters.strategy_put_byte, DeflateSetters.strategy_set_strm; reflexivity).
  (* both: registers sp, s5, s3 = S, s0 = S + 40 from the entry; a1 = gzhead = 0, a0 = S + 16 and a5 = its shadow
     address from gzb_blk *)
  destruct (gzn_hdrS R3 m1a M3 (gzb_st X) regs0 HDI3 HAF3 HFR3
              ltac:(kreg HREG) ltac:(kreg HREG)
              ltac:(kreg HREG) ltac:(kreg HREG)
              C11 C10 C15 ltac:(lia) ltac:(lia) ltac:(rewrite Gl; lia) ltac:(rewrite Gs; lia))
    as (R4 & M4 & Hms4 & HDI4 & HAF4 & HFR4 & D1 & D10 & D2 & D23 & D24 & Hfr4).
  (* flush_pending *)
  destruct (call_fpS R4 m1a M4 (gzn_st (gzb_st X)) _ HDI4 HAF4 D10 D2 D1 ltac:(apply ret_ok_even; reflexivity) Hfpa)
    as (R5 & M5 & Hms5 & HDI5 & HAF5 & E2 & E1 & Hfr5).
  pose proof (frame_DI2S m1a M4 M5 _ _ regs0 HDI4 HDI5 HFR4) as HFR5.
  (* the pending test *)
  rewrite (stg_gzn_eq gzh X G0). cbv zeta.
  set (X' := flush_pending (gzn_st (gzb_st X))) in *.
  assert (Hag1 : agree_out ((SP, DEFL_FR6a) :: FrameA.fake_out L) m1 m1a).
  { apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; unfold DEFL_FR6a; lia]. }
  (* DeflStgA r2's item (f): the keep, from the same frame-only write *)
  assert (Hkp1 : FrameA.fk_keep_out [(SP, DEFL_FR6a)] LB m1 m1a).
  { apply KeepA6a.keep_of_agreeA.
    apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; unfold DEFL_FR6a; lia]. }
  assert (Hms15 : mstepsF s6a_segs RNG (mkst regs (dstg_pc D_GZ) m s6a_rom)
                    (mkst R5 ((waddr! (AddrAU.f_deflate + 0x1424)) : word) M5 s6a_rom)).
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
    eapply mstepsF_trans; [exact Hms3|]. eapply mstepsF_trans; [exact Hms4|]. exact Hms5. }
  destruct (Z.eqb_spec (ds_pending X') 0) as [EP|EP]; cbn [negb fst snd].
  - (* both: s0 = S + 40 from the entry; s7 / s8 = S + 8 and its shadow address from gzn_hdr's exit, kept by the
       call (FP_CLOB6a holds neither) *)
    destruct (gzf_ex R5 m1a M5 X' regs0 HDI5 HAF5 HFR5 E2
                ltac:(kreg HREG) ltac:(kreg HREG) ltac:(kreg HREG)
                EP ltac:(rewrite Hsf; unfold BUSY_STATE; lia))
      as (R6 & Hms6 & F10 & F11 & F12 & Hfr6).
    exists R6, M5, m1a. split; [eapply mstepsF_trans; [exact Hms15 | exact Hms6]|].
    split; [exact Hag1|]. split; [exact Hkp1|]. split; [exact HDI5|].
    split; [chase; reflexivity|]. split; [chase; reflexivity|].
    split; [|split; [|exact I]].
    + split; [exact HAF5|]. split; [exact (proj1 HFR5)|]. split; [exact (proj1 (proj2 HFR5))|].
      split; [intros _; exact (proj2 (proj2 HFR5))|].
      eapply DI_heapD; [exact HKM | exact HDI5].
    + intros r v Hin. cbn [dreg_of app In] in Hin.
      repeat (destruct Hin as [Hin|Hin];
        [injection Hin as <- <-; chase;
         first [ assumption | apply HREG; cbn [dreg_of app In]; tauto ] |]).
      destruct Hin.
  - destruct (gzf_ret R5 m1a M5 X' regs0 HDI5 HAF5 HFR5 E2
                ltac:(kreg HREG) EP Hpf)
      as (R6 & M6 & Hms6 & HDI6 & HAF6 & HFR6 & F10 & F2 & Hfr6).
    exists R6, M6, m1a. split; [eapply mstepsF_trans; [exact Hms15 | exact Hms6]|].
    split; [exact Hag1|]. split; [exact Hkp1|]. split; [exact HDI6|].
    split; [chase; reflexivity|]. split; [chase; reflexivity|].
    split; [exact HAF6|]. split; [exact (proj1 HFR6)|]. split; [eapply DI_heapD; [exact HKM | exact HDI6]|].
    split; [exact F2 | exact F10].
Qed.

End Walk.
End FXG.
